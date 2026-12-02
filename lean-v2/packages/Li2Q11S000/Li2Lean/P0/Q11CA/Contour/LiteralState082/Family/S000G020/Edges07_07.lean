/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G020.Coordinates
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
def q11EdgeS000G020082P07U : Rat := ((800677931378072491603 : Rat) / 625154539383569250625)
def q11EdgeS000G020082P07LogArgument : Rat := ((641591662284229053833950198192900505509609 : Rat) / 390818198111882637245220043775024062890625)
def q11EdgeS000G020082P07AtanArgument : Rat := ((800677931378072491603 : Rat) / 22505832318750000000)
theorem q11EdgeS000G020082P07U_exact : q11EdgeS000G020082X - pinnedEdge 7 = q11EdgeS000G020082P07U := by
  have hBridge1 : q11EdgeS000G020082X = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625154539383569250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031814305476703188449 : Int) * 32 - (36 : Int) * 5001236315068554005000) * (625154539383569250625 : Int) = (800677931378072491603 : Int) * 5001236315068554005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G020082X - pinnedEdge 7) = N3.frac (800677931378072491603) (625154539383569250625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G020082P07U = N3.frac (800677931378072491603) (625154539383569250625) := rfl
  have hInt9 : (625154539383569250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625154539383569250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (800677931378072491603 : Int) * 625154539383569250625 = (800677931378072491603 : Int) * 625154539383569250625 := rfl
  have hBridge12 : (q11EdgeS000G020082X - pinnedEdge 7) = q11EdgeS000G020082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G020082P07LogArgument_exact : q11EdgeS000G020082P07U ^ 2 + q11EdgeS000G020082Y ^ 2 = q11EdgeS000G020082P07LogArgument := by
  have hBridge1 : q11EdgeS000G020082P07U = N3.frac (800677931378072491603) (625154539383569250625) := rfl
  have hInt2 : (625154539383569250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625154539383569250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390818198111882637245220043775024062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (800677931378072491603 : Int) * (800677931378072491603 : Int) * (390818198111882637245220043775024062890625 : Int) = (641085149795869361832348635692900505509609 : Int) * 625154539383569250625 * 625154539383569250625 := rfl
  have hBridge6 : (q11EdgeS000G020082P07U * q11EdgeS000G020082P07U) = N3.frac (641085149795869361832348635692900505509609) (390818198111882637245220043775024062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P07U ^ 2) = (q11EdgeS000G020082P07U * q11EdgeS000G020082P07U) := pow_two q11EdgeS000G020082P07U
  have hBridge8 : (q11EdgeS000G020082P07U ^ 2) = N3.frac (641085149795869361832348635692900505509609) (390818198111882637245220043775024062890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt10 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36009331710000000 : Int) * (36009331710000000 : Int) * (1000494587166419551347763312064061601 : Int) = (1296671970200811524100000000000000 : Int) * 1000247263013710801 * 1000247263013710801 := rfl
  have hBridge14 : (q11EdgeS000G020082Y * q11EdgeS000G020082Y) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G020082Y ^ 2) = (q11EdgeS000G020082Y * q11EdgeS000G020082Y) := pow_two q11EdgeS000G020082Y
  have hBridge16 : (q11EdgeS000G020082Y ^ 2) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := hBridge15.trans hBridge14
  have hInt17 : (390818198111882637245220043775024062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390818198111882637245220043775024062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((641085149795869361832348635692900505509609 : Int) * 1000494587166419551347763312064061601 + (1296671970200811524100000000000000 : Int) * 390818198111882637245220043775024062890625) * (390818198111882637245220043775024062890625 : Int) = (641591662284229053833950198192900505509609 : Int) * 390818198111882637245220043775024062890625 * 1000494587166419551347763312064061601 := rfl
  have hBridge21 : ((q11EdgeS000G020082P07U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = N3.frac (641591662284229053833950198192900505509609) (390818198111882637245220043775024062890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G020082P07LogArgument = N3.frac (641591662284229053833950198192900505509609) (390818198111882637245220043775024062890625) := rfl
  have hInt23 : (390818198111882637245220043775024062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390818198111882637245220043775024062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641591662284229053833950198192900505509609 : Int) * 390818198111882637245220043775024062890625 = (641591662284229053833950198192900505509609 : Int) * 390818198111882637245220043775024062890625 := rfl
  have hBridge26 : ((q11EdgeS000G020082P07U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = q11EdgeS000G020082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G020082P07AtanArgument_exact : q11EdgeS000G020082P07U / q11EdgeS000G020082Y = q11EdgeS000G020082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G020082P07U = N3.frac (800677931378072491603) (625154539383569250625) := rfl
  have hBridge2 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt3 : (625154539383569250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22505832318750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36009331710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (800677931378072491603 : Int) * 1000247263013710801 * (22505832318750000000 : Int) = (800677931378072491603 : Int) * 625154539383569250625 * (36009331710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G020082P07U / q11EdgeS000G020082Y) = N3.frac (800677931378072491603) (22505832318750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G020082P07AtanArgument = N3.frac (800677931378072491603) (22505832318750000000) := rfl
  have hInt10 : (22505832318750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22505832318750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800677931378072491603 : Int) * 22505832318750000000 = (800677931378072491603 : Int) * 22505832318750000000 := rfl
  have hBridge13 : (q11EdgeS000G020082P07U / q11EdgeS000G020082Y) = q11EdgeS000G020082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G020082P07LogK : Int := 1
def q11EdgeS000G020082P07LogDown : Rat := ((451256809671 : Rat) / 549755813888)
def q11EdgeS000G020082P07LogUp : Rat := ((902513619343 : Rat) / 1099511627776)
def q11EdgeS000G020082P07LogY : Rat := ((-98499004217 : Rat) / 1001012623559)
theorem q11EdgeS000G020082P07LogK_exact : logRed q11EdgeS000G020082P07LogArgument = q11EdgeS000G020082P07LogK := by
  have hBridge1 : q11EdgeS000G020082P07LogArgument = N3.frac (641591662284229053833950198192900505509609) (390818198111882637245220043775024062890625) := rfl
  have hInt2 : (390818198111882637245220043775024062890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (22480997825123114170798876345113776228539 : Int) * 641591662284229053833950198192900505509609 + (-36906215816234105250838178523559769956146 : Int) * 390818198111882637245220043775024062890625 = 1 := rfl
  have hBridge4 : q11EdgeS000G020082P07LogArgument.num = (641591662284229053833950198192900505509609 : Int) ∧ q11EdgeS000G020082P07LogArgument.den = (390818198111882637245220043775024062890625 : Nat) := N3.canonical hInt2 (22480997825123114170798876345113776228539) (-36906215816234105250838178523559769956146) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 641591662284229053833950198192900505509609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (641591662284229053833950198192900505509609 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 641591662284229053833950198192900505509609 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390818198111882637245220043775024062890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390818198111882637245220043775024062890625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390818198111882637245220043775024062890625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (390818198111882637245220043775024062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390818198111882637245220043775024062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641591662284229053833950198192900505509609 : Int) * 1 * (390818198111882637245220043775024062890625 : Int) = (641591662284229053833950198192900505509609 : Int) * 390818198111882637245220043775024062890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G020082P07LogArgument / pow2z (0 : Int)) = N3.frac (641591662284229053833950198192900505509609) (390818198111882637245220043775024062890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (390818198111882637245220043775024062890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390818198111882637245220043775024062890624 rfl
  have hInt41 : (4 : Int) * 390818198111882637245220043775024062890625 < (641591662284229053833950198192900505509609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361502194405156612520970419478605264966326 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G020082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G020082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G020082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 641591662284229053833950198192900505509609 : Int) - (Nat.log2 390818198111882637245220043775024062890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G020082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G020082P07LogDown_exact : rdn (q11EdgeS000G020082P07LogArgument / pow2z q11EdgeS000G020082P07LogK) = q11EdgeS000G020082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G020082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G020082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P07LogArgument = N3.frac (641591662284229053833950198192900505509609) (390818198111882637245220043775024062890625) := rfl
  have hInt10 : (390818198111882637245220043775024062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781636396223765274490440087550048125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641591662284229053833950198192900505509609 : Int) * 1 * (781636396223765274490440087550048125781250 : Int) = (641591662284229053833950198192900505509609 : Int) * 390818198111882637245220043775024062890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P07LogArgument / pow2z q11EdgeS000G020082P07LogK) = N3.frac (641591662284229053833950198192900505509609) (781636396223765274490440087550048125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781636396223765274490440087550048125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902513619342 : Int) * 781636396223765274490440087550048125781250 ≤ (641591662284229053833950198192900505509609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 294374158775727833992560894563849138362084 rfl
  have hInt18 : (641591662284229053833950198192900505509609 : Int) * 1099511627776 < ((902513619342 : Int)+1) * 781636396223765274490440087550048125781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487262237448037440497879192986198987419165 rfl
  have hBridge19 : (rdn (q11EdgeS000G020082P07LogArgument / pow2z q11EdgeS000G020082P07LogK)) = N3.frac (902513619342) 1099511627776 := root129_rdn_cert (902513619342 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082P07LogDown = N3.frac (451256809671) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902513619342 : Int) * 549755813888 = (451256809671 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G020082P07LogArgument / pow2z q11EdgeS000G020082P07LogK)) = q11EdgeS000G020082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082P07LogUp_exact : rup (q11EdgeS000G020082P07LogArgument / pow2z q11EdgeS000G020082P07LogK) = q11EdgeS000G020082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G020082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G020082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P07LogArgument = N3.frac (641591662284229053833950198192900505509609) (390818198111882637245220043775024062890625) := rfl
  have hInt10 : (390818198111882637245220043775024062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781636396223765274490440087550048125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641591662284229053833950198192900505509609 : Int) * 1 * (781636396223765274490440087550048125781250 : Int) = (641591662284229053833950198192900505509609 : Int) * 390818198111882637245220043775024062890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P07LogArgument / pow2z q11EdgeS000G020082P07LogK) = N3.frac (641591662284229053833950198192900505509609) (781636396223765274490440087550048125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781636396223765274490440087550048125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902513619343 : Int)-1) * 781636396223765274490440087550048125781250 < (641591662284229053833950198192900505509609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294374158775727833992560894563849138362083 rfl
  have hInt18 : (641591662284229053833950198192900505509609 : Int) * 1099511627776 ≤ (902513619343 : Int) * 781636396223765274490440087550048125781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 487262237448037440497879192986198987419166 rfl
  have hBridge19 : (rup (q11EdgeS000G020082P07LogArgument / pow2z q11EdgeS000G020082P07LogK)) = N3.frac (902513619343) 1099511627776 := root129_rup_cert (902513619343 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082P07LogUp = N3.frac (902513619343) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902513619343 : Int) * 1099511627776 = (902513619343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G020082P07LogArgument / pow2z q11EdgeS000G020082P07LogK)) = q11EdgeS000G020082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082P07LogY_exact : logCoordinate q11EdgeS000G020082P07LogDown = q11EdgeS000G020082P07LogY := by
  have hBridge1 : q11EdgeS000G020082P07LogDown = N3.frac (451256809671) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((451256809671 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-98499004217 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G020082P07LogDown - (1 : Rat)) = N3.frac (-98499004217) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((451256809671 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1001012623559 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G020082P07LogDown + (1 : Rat)) = N3.frac (1001012623559) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-98499004217 : Int) * 549755813888 * (1001012623559 : Int) = (-98499004217 : Int) * 549755813888 * (1001012623559 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G020082P07LogDown - (1 : Rat)) / (q11EdgeS000G020082P07LogDown + (1 : Rat))) = N3.frac (-98499004217) (1001012623559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G020082P07LogDown = ((q11EdgeS000G020082P07LogDown - (1 : Rat)) / (q11EdgeS000G020082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G020082P07LogDown = N3.frac (-98499004217) (1001012623559) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G020082P07LogY = N3.frac (-98499004217) (1001012623559) := rfl
  have hInt23 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-98499004217 : Int) * 1001012623559 = (-98499004217 : Int) * 1001012623559 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G020082P07LogDown = q11EdgeS000G020082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G020082P07LogH0 : Rat := ((3511610785202946495265096140552541112505743293384369281998733479590470204471527305374274632709599452621853764925262633307308 : Rat) / 3500247725335800931587048743469065949085087715987442756766515704105838327864593895856518836113656517219128328230290767929465)
def q11EdgeS000G020082P07LogH1 : Rat := ((1171201486222529994393849545743897693555755069516148773745926234594747038196978526886190418719421987 : Rat) / 3493169611728234640781757191864990011561135963400757080939058895854669378681835101824871265954952265)
def q11EdgeS000G020082P07LogH2 : Rat := ((702079762139368809450907154416845065445142656928472079055047583495603854688 : Rat) / 3486105811305383528588858536663217472120081539426573293756909633942629751065)
def q11EdgeS000G020082P07LogH3 : Rat := ((100156110500995915924719830831728830074297695399055 : Rat) / 695811259024696524932015815835462024914862600449173)
def q11EdgeS000G020082P07LogH4 : Rat := ((11109607482254859914139092 : Rat) / 99200600979922751940821619)
def q11EdgeS000G020082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082P07LogP1 : Rat := ((9702053831740583783089 : Rat) / 1002026272524472241826481)
def q11EdgeS000G020082P07LogP2 : Rat := ((94129848553992144021338675267692415002381921 : Rat) / 1004056650829287914764813587064158766110912843361)
def q11EdgeS000G020082P07LogP3 : Rat := ((913252857844420330589842778422289275175356719244883933000199133969 : Rat) / 1006091143233876920227664801345805908259763792042301094879338999694842641)
def q11EdgeS000G020082P07LogP4 : Rat := ((8860428388797496926752732156298145593646988624950695002318381125996819369664103547650241 : Rat) / 1008129758074526591856206981779217896554440393477851971410983808327465910153487763874421721776321)
def q11EdgeS000G020082P07LogP5 : Rat := ((85964353200395802117376894628277703747416556351854715193614139366112287379197481062627945910645912456382574449 : Rat) / 1010172503704415853271875539240711673617629932463908443511259943464888406310128108472299808402209673079113514640776556401)
def q11EdgeS000G020082P07LogP6 : Rat := ((834030782361001008553162519863406633623554681144071168913027285132547035769792189042872633156223398550536593841045279808337609692961 : Rat) / 1012219388493649445041040614228917094108606932146723524712107508372928818255151900982106057262739591432675230680061440128624974281719013751854881)
theorem q11EdgeS000G020082P07LogH6_exact : hsum (q11EdgeS000G020082P07LogY ^ 2) 6 0 = q11EdgeS000G020082P07LogH6 := by
  have hBridge1 : q11EdgeS000G020082P07LogY = N3.frac (-98499004217) (1001012623559) := rfl
  have hInt2 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98499004217 : Int) * (-98499004217 : Int) * (1002026272524472241826481 : Int) = (9702053831740583783089 : Int) * 1001012623559 * 1001012623559 := rfl
  have hBridge6 : (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) = N3.frac (9702053831740583783089) (1002026272524472241826481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P07LogY ^ 2) = (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) := pow_two q11EdgeS000G020082P07LogY
  have hBridge8 : (q11EdgeS000G020082P07LogY ^ 2) = N3.frac (9702053831740583783089) (1002026272524472241826481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G020082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G020082P07LogH5_exact : hsum (q11EdgeS000G020082P07LogY ^ 2) 5 1 = q11EdgeS000G020082P07LogH5 := by
  have hBridge1 : q11EdgeS000G020082P07LogY = N3.frac (-98499004217) (1001012623559) := rfl
  have hInt2 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98499004217 : Int) * (-98499004217 : Int) * (1002026272524472241826481 : Int) = (9702053831740583783089 : Int) * 1001012623559 * 1001012623559 := rfl
  have hBridge6 : (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) = N3.frac (9702053831740583783089) (1002026272524472241826481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P07LogY ^ 2) = (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) := pow_two q11EdgeS000G020082P07LogY
  have hBridge8 : (q11EdgeS000G020082P07LogY ^ 2) = N3.frac (9702053831740583783089) (1002026272524472241826481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9702053831740583783089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1002026272524472241826481 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G020082P07LogY ^ 2) * q11EdgeS000G020082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082P07LogY ^ 2) * q11EdgeS000G020082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082P07LogY ^ 2) * q11EdgeS000G020082P07LogH6)) = q11EdgeS000G020082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P07LogY ^ 2) 5 0 q11EdgeS000G020082P07LogH6 q11EdgeS000G020082P07LogH5 q11EdgeS000G020082P07LogH6_exact hBridge32
theorem q11EdgeS000G020082P07LogH4_exact : hsum (q11EdgeS000G020082P07LogY ^ 2) 4 2 = q11EdgeS000G020082P07LogH4 := by
  have hBridge1 : q11EdgeS000G020082P07LogY = N3.frac (-98499004217) (1001012623559) := rfl
  have hInt2 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98499004217 : Int) * (-98499004217 : Int) * (1002026272524472241826481 : Int) = (9702053831740583783089 : Int) * 1001012623559 * 1001012623559 := rfl
  have hBridge6 : (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) = N3.frac (9702053831740583783089) (1002026272524472241826481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P07LogY ^ 2) = (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) := pow_two q11EdgeS000G020082P07LogY
  have hBridge8 : (q11EdgeS000G020082P07LogY ^ 2) = N3.frac (9702053831740583783089) (1002026272524472241826481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P07LogH4 = N3.frac (11109607482254859914139092) (99200600979922751940821619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11022288997769194660091291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9702053831740583783089 : Int) * (1 : Int) * (11022288997769194660091291 : Int) = (9702053831740583783089 : Int) * 1002026272524472241826481 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G020082P07LogY ^ 2) * q11EdgeS000G020082P07LogH5) = N3.frac (9702053831740583783089) (11022288997769194660091291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11022288997769194660091291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99200600979922751940821619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11022288997769194660091291 + (9702053831740583783089 : Int) * 9) * (99200600979922751940821619 : Int) = (11109607482254859914139092 : Int) * 9 * 11022288997769194660091291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082P07LogY ^ 2) * q11EdgeS000G020082P07LogH5)) = N3.frac (11109607482254859914139092) (99200600979922751940821619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99200600979922751940821619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99200600979922751940821619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11109607482254859914139092 : Int) * 99200600979922751940821619 = (11109607482254859914139092 : Int) * 99200600979922751940821619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082P07LogY ^ 2) * q11EdgeS000G020082P07LogH5)) = q11EdgeS000G020082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P07LogY ^ 2) 4 1 q11EdgeS000G020082P07LogH5 q11EdgeS000G020082P07LogH4 q11EdgeS000G020082P07LogH5_exact hBridge32
theorem q11EdgeS000G020082P07LogH3_exact : hsum (q11EdgeS000G020082P07LogY ^ 2) 3 3 = q11EdgeS000G020082P07LogH3 := by
  have hBridge1 : q11EdgeS000G020082P07LogY = N3.frac (-98499004217) (1001012623559) := rfl
  have hInt2 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98499004217 : Int) * (-98499004217 : Int) * (1002026272524472241826481 : Int) = (9702053831740583783089 : Int) * 1001012623559 * 1001012623559 := rfl
  have hBridge6 : (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) = N3.frac (9702053831740583783089) (1002026272524472241826481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P07LogY ^ 2) = (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) := pow_two q11EdgeS000G020082P07LogY
  have hBridge8 : (q11EdgeS000G020082P07LogY ^ 2) = N3.frac (9702053831740583783089) (1002026272524472241826481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P07LogH3 = N3.frac (100156110500995915924719830831728830074297695399055) (695811259024696524932015815835462024914862600449173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P07LogH4 = N3.frac (11109607482254859914139092) (99200600979922751940821619) := rfl
  have hInt19 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99200600979922751940821619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99401608432099503561716545119351717844980371492739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9702053831740583783089 : Int) * (11109607482254859914139092 : Int) * (99401608432099503561716545119351717844980371492739 : Int) = (107786009842344623286183673196730318473903415188 : Int) * 1002026272524472241826481 * 99200600979922751940821619 := rfl
  have hBridge23 : ((q11EdgeS000G020082P07LogY ^ 2) * q11EdgeS000G020082P07LogH4) = N3.frac (107786009842344623286183673196730318473903415188) (99401608432099503561716545119351717844980371492739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99401608432099503561716545119351717844980371492739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (695811259024696524932015815835462024914862600449173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99401608432099503561716545119351717844980371492739 + (107786009842344623286183673196730318473903415188 : Int) * 7) * (695811259024696524932015815835462024914862600449173 : Int) = (100156110500995915924719830831728830074297695399055 : Int) * 7 * 99401608432099503561716545119351717844980371492739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082P07LogY ^ 2) * q11EdgeS000G020082P07LogH4)) = N3.frac (100156110500995915924719830831728830074297695399055) (695811259024696524932015815835462024914862600449173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (695811259024696524932015815835462024914862600449173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (695811259024696524932015815835462024914862600449173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100156110500995915924719830831728830074297695399055 : Int) * 695811259024696524932015815835462024914862600449173 = (100156110500995915924719830831728830074297695399055 : Int) * 695811259024696524932015815835462024914862600449173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082P07LogY ^ 2) * q11EdgeS000G020082P07LogH4)) = q11EdgeS000G020082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P07LogY ^ 2) 3 2 q11EdgeS000G020082P07LogH4 q11EdgeS000G020082P07LogH3 q11EdgeS000G020082P07LogH4_exact hBridge32
theorem q11EdgeS000G020082P07LogH2_exact : hsum (q11EdgeS000G020082P07LogY ^ 2) 2 4 = q11EdgeS000G020082P07LogH2 := by
  have hBridge1 : q11EdgeS000G020082P07LogY = N3.frac (-98499004217) (1001012623559) := rfl
  have hInt2 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98499004217 : Int) * (-98499004217 : Int) * (1002026272524472241826481 : Int) = (9702053831740583783089 : Int) * 1001012623559 * 1001012623559 := rfl
  have hBridge6 : (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) = N3.frac (9702053831740583783089) (1002026272524472241826481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P07LogY ^ 2) = (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) := pow_two q11EdgeS000G020082P07LogY
  have hBridge8 : (q11EdgeS000G020082P07LogY ^ 2) = N3.frac (9702053831740583783089) (1002026272524472241826481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P07LogH2 = N3.frac (702079762139368809450907154416845065445142656928472079055047583495603854688) (3486105811305383528588858536663217472120081539426573293756909633942629751065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P07LogH3 = N3.frac (100156110500995915924719830831728830074297695399055) (695811259024696524932015815835462024914862600449173) := rfl
  have hInt19 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (695811259024696524932015815835462024914862600449173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (697221162261076705717771707332643494424016307885314658751381926788525950213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9702053831740583783089 : Int) * (100156110500995915924719830831728830074297695399055 : Int) * (697221162261076705717771707332643494424016307885314658751381926788525950213 : Int) = (971719975658420746627089416840314204225269808631484060733131341415580895 : Int) * 1002026272524472241826481 * 695811259024696524932015815835462024914862600449173 := rfl
  have hBridge23 : ((q11EdgeS000G020082P07LogY ^ 2) * q11EdgeS000G020082P07LogH3) = N3.frac (971719975658420746627089416840314204225269808631484060733131341415580895) (697221162261076705717771707332643494424016307885314658751381926788525950213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (697221162261076705717771707332643494424016307885314658751381926788525950213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3486105811305383528588858536663217472120081539426573293756909633942629751065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 697221162261076705717771707332643494424016307885314658751381926788525950213 + (971719975658420746627089416840314204225269808631484060733131341415580895 : Int) * 5) * (3486105811305383528588858536663217472120081539426573293756909633942629751065 : Int) = (702079762139368809450907154416845065445142656928472079055047583495603854688 : Int) * 5 * 697221162261076705717771707332643494424016307885314658751381926788525950213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082P07LogY ^ 2) * q11EdgeS000G020082P07LogH3)) = N3.frac (702079762139368809450907154416845065445142656928472079055047583495603854688) (3486105811305383528588858536663217472120081539426573293756909633942629751065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3486105811305383528588858536663217472120081539426573293756909633942629751065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3486105811305383528588858536663217472120081539426573293756909633942629751065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (702079762139368809450907154416845065445142656928472079055047583495603854688 : Int) * 3486105811305383528588858536663217472120081539426573293756909633942629751065 = (702079762139368809450907154416845065445142656928472079055047583495603854688 : Int) * 3486105811305383528588858536663217472120081539426573293756909633942629751065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082P07LogY ^ 2) * q11EdgeS000G020082P07LogH3)) = q11EdgeS000G020082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P07LogY ^ 2) 2 3 q11EdgeS000G020082P07LogH3 q11EdgeS000G020082P07LogH2 q11EdgeS000G020082P07LogH3_exact hBridge32
theorem q11EdgeS000G020082P07LogH1_exact : hsum (q11EdgeS000G020082P07LogY ^ 2) 1 5 = q11EdgeS000G020082P07LogH1 := by
  have hBridge1 : q11EdgeS000G020082P07LogY = N3.frac (-98499004217) (1001012623559) := rfl
  have hInt2 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98499004217 : Int) * (-98499004217 : Int) * (1002026272524472241826481 : Int) = (9702053831740583783089 : Int) * 1001012623559 * 1001012623559 := rfl
  have hBridge6 : (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) = N3.frac (9702053831740583783089) (1002026272524472241826481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P07LogY ^ 2) = (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) := pow_two q11EdgeS000G020082P07LogY
  have hBridge8 : (q11EdgeS000G020082P07LogY ^ 2) = N3.frac (9702053831740583783089) (1002026272524472241826481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P07LogH1 = N3.frac (1171201486222529994393849545743897693555755069516148773745926234594747038196978526886190418719421987) (3493169611728234640781757191864990011561135963400757080939058895854669378681835101824871265954952265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P07LogH2 = N3.frac (702079762139368809450907154416845065445142656928472079055047583495603854688) (3486105811305383528588858536663217472120081539426573293756909633942629751065) := rfl
  have hInt19 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3486105811305383528588858536663217472120081539426573293756909633942629751065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3493169611728234640781757191864990011561135963400757080939058895854669378681835101824871265954952265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9702053831740583783089 : Int) * (702079762139368809450907154416845065445142656928472079055047583495603854688 : Int) * (3493169611728234640781757191864990011561135963400757080939058895854669378681835101824871265954952265 : Int) = (6811615646451780799930481788901023035376415049229746766239935976523911969700159611233330067771232 : Int) * 1002026272524472241826481 * 3486105811305383528588858536663217472120081539426573293756909633942629751065 := rfl
  have hBridge23 : ((q11EdgeS000G020082P07LogY ^ 2) * q11EdgeS000G020082P07LogH2) = N3.frac (6811615646451780799930481788901023035376415049229746766239935976523911969700159611233330067771232) (3493169611728234640781757191864990011561135963400757080939058895854669378681835101824871265954952265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3493169611728234640781757191864990011561135963400757080939058895854669378681835101824871265954952265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3493169611728234640781757191864990011561135963400757080939058895854669378681835101824871265954952265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3493169611728234640781757191864990011561135963400757080939058895854669378681835101824871265954952265 + (6811615646451780799930481788901023035376415049229746766239935976523911969700159611233330067771232 : Int) * 3) * (3493169611728234640781757191864990011561135963400757080939058895854669378681835101824871265954952265 : Int) = (1171201486222529994393849545743897693555755069516148773745926234594747038196978526886190418719421987 : Int) * 3 * 3493169611728234640781757191864990011561135963400757080939058895854669378681835101824871265954952265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082P07LogY ^ 2) * q11EdgeS000G020082P07LogH2)) = N3.frac (1171201486222529994393849545743897693555755069516148773745926234594747038196978526886190418719421987) (3493169611728234640781757191864990011561135963400757080939058895854669378681835101824871265954952265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3493169611728234640781757191864990011561135963400757080939058895854669378681835101824871265954952265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3493169611728234640781757191864990011561135963400757080939058895854669378681835101824871265954952265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1171201486222529994393849545743897693555755069516148773745926234594747038196978526886190418719421987 : Int) * 3493169611728234640781757191864990011561135963400757080939058895854669378681835101824871265954952265 = (1171201486222529994393849545743897693555755069516148773745926234594747038196978526886190418719421987 : Int) * 3493169611728234640781757191864990011561135963400757080939058895854669378681835101824871265954952265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082P07LogY ^ 2) * q11EdgeS000G020082P07LogH2)) = q11EdgeS000G020082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P07LogY ^ 2) 1 4 q11EdgeS000G020082P07LogH2 q11EdgeS000G020082P07LogH1 q11EdgeS000G020082P07LogH2_exact hBridge32
theorem q11EdgeS000G020082P07LogH0_exact : hsum (q11EdgeS000G020082P07LogY ^ 2) 0 6 = q11EdgeS000G020082P07LogH0 := by
  have hBridge1 : q11EdgeS000G020082P07LogY = N3.frac (-98499004217) (1001012623559) := rfl
  have hInt2 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98499004217 : Int) * (-98499004217 : Int) * (1002026272524472241826481 : Int) = (9702053831740583783089 : Int) * 1001012623559 * 1001012623559 := rfl
  have hBridge6 : (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) = N3.frac (9702053831740583783089) (1002026272524472241826481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P07LogY ^ 2) = (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) := pow_two q11EdgeS000G020082P07LogY
  have hBridge8 : (q11EdgeS000G020082P07LogY ^ 2) = N3.frac (9702053831740583783089) (1002026272524472241826481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P07LogH0 = N3.frac (3511610785202946495265096140552541112505743293384369281998733479590470204471527305374274632709599452621853764925262633307308) (3500247725335800931587048743469065949085087715987442756766515704105838327864593895856518836113656517219128328230290767929465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P07LogH1 = N3.frac (1171201486222529994393849545743897693555755069516148773745926234594747038196978526886190418719421987) (3493169611728234640781757191864990011561135963400757080939058895854669378681835101824871265954952265) := rfl
  have hInt19 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3493169611728234640781757191864990011561135963400757080939058895854669378681835101824871265954952265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3500247725335800931587048743469065949085087715987442756766515704105838327864593895856518836113656517219128328230290767929465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9702053831740583783089 : Int) * (1171201486222529994393849545743897693555755069516148773745926234594747038196978526886190418719421987 : Int) * (3500247725335800931587048743469065949085087715987442756766515704105838327864593895856518836113656517219128328230290767929465 : Int) = (11363059867145563678047397083475163420655577396926525232217775484631876606933409517755796595942935402725436694971865377843 : Int) * 1002026272524472241826481 * 3493169611728234640781757191864990011561135963400757080939058895854669378681835101824871265954952265 := rfl
  have hBridge23 : ((q11EdgeS000G020082P07LogY ^ 2) * q11EdgeS000G020082P07LogH1) = N3.frac (11363059867145563678047397083475163420655577396926525232217775484631876606933409517755796595942935402725436694971865377843) (3500247725335800931587048743469065949085087715987442756766515704105838327864593895856518836113656517219128328230290767929465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3500247725335800931587048743469065949085087715987442756766515704105838327864593895856518836113656517219128328230290767929465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3500247725335800931587048743469065949085087715987442756766515704105838327864593895856518836113656517219128328230290767929465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3500247725335800931587048743469065949085087715987442756766515704105838327864593895856518836113656517219128328230290767929465 + (11363059867145563678047397083475163420655577396926525232217775484631876606933409517755796595942935402725436694971865377843 : Int) * 1) * (3500247725335800931587048743469065949085087715987442756766515704105838327864593895856518836113656517219128328230290767929465 : Int) = (3511610785202946495265096140552541112505743293384369281998733479590470204471527305374274632709599452621853764925262633307308 : Int) * 1 * 3500247725335800931587048743469065949085087715987442756766515704105838327864593895856518836113656517219128328230290767929465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082P07LogY ^ 2) * q11EdgeS000G020082P07LogH1)) = N3.frac (3511610785202946495265096140552541112505743293384369281998733479590470204471527305374274632709599452621853764925262633307308) (3500247725335800931587048743469065949085087715987442756766515704105838327864593895856518836113656517219128328230290767929465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3500247725335800931587048743469065949085087715987442756766515704105838327864593895856518836113656517219128328230290767929465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3500247725335800931587048743469065949085087715987442756766515704105838327864593895856518836113656517219128328230290767929465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3511610785202946495265096140552541112505743293384369281998733479590470204471527305374274632709599452621853764925262633307308 : Int) * 3500247725335800931587048743469065949085087715987442756766515704105838327864593895856518836113656517219128328230290767929465 = (3511610785202946495265096140552541112505743293384369281998733479590470204471527305374274632709599452621853764925262633307308 : Int) * 3500247725335800931587048743469065949085087715987442756766515704105838327864593895856518836113656517219128328230290767929465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082P07LogY ^ 2) * q11EdgeS000G020082P07LogH1)) = q11EdgeS000G020082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P07LogY ^ 2) 0 5 q11EdgeS000G020082P07LogH1 q11EdgeS000G020082P07LogH0 q11EdgeS000G020082P07LogH1_exact hBridge32
theorem q11EdgeS000G020082P07LogP0_exact : (q11EdgeS000G020082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G020082P07LogP0 := by
  have hBridge1 : q11EdgeS000G020082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G020082P07LogP1_exact : (q11EdgeS000G020082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G020082P07LogP1 := by
  have hBridge1 : q11EdgeS000G020082P07LogP1 = N3.frac (9702053831740583783089) (1002026272524472241826481) := rfl
  have hBridge2 : q11EdgeS000G020082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082P07LogY = N3.frac (-98499004217) (1001012623559) := rfl
  have hInt4 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98499004217 : Int) * (-98499004217 : Int) * (1002026272524472241826481 : Int) = (9702053831740583783089 : Int) * 1001012623559 * 1001012623559 := rfl
  have hBridge8 : (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) = N3.frac (9702053831740583783089) (1002026272524472241826481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P07LogY ^ 2) = (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) := pow_two q11EdgeS000G020082P07LogY
  have hBridge10 : (q11EdgeS000G020082P07LogY ^ 2) = N3.frac (9702053831740583783089) (1002026272524472241826481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9702053831740583783089 : Int) * (1002026272524472241826481 : Int) = (9702053831740583783089 : Int) * 1 * 1002026272524472241826481 := rfl
  have hBridge15 : (q11EdgeS000G020082P07LogP0 * (q11EdgeS000G020082P07LogY ^ 2)) = N3.frac (9702053831740583783089) (1002026272524472241826481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9702053831740583783089 : Int) * 1002026272524472241826481 = (9702053831740583783089 : Int) * 1002026272524472241826481 := rfl
  have hBridge19 : (q11EdgeS000G020082P07LogP0 * (q11EdgeS000G020082P07LogY ^ 2)) = q11EdgeS000G020082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P07LogY ^ 2) 0 q11EdgeS000G020082P07LogP0 q11EdgeS000G020082P07LogP1 q11EdgeS000G020082P07LogP0_exact hBridge19
theorem q11EdgeS000G020082P07LogP2_exact : (q11EdgeS000G020082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G020082P07LogP2 := by
  have hBridge1 : q11EdgeS000G020082P07LogP2 = N3.frac (94129848553992144021338675267692415002381921) (1004056650829287914764813587064158766110912843361) := rfl
  have hBridge2 : q11EdgeS000G020082P07LogP1 = N3.frac (9702053831740583783089) (1002026272524472241826481) := rfl
  have hBridge3 : q11EdgeS000G020082P07LogY = N3.frac (-98499004217) (1001012623559) := rfl
  have hInt4 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98499004217 : Int) * (-98499004217 : Int) * (1002026272524472241826481 : Int) = (9702053831740583783089 : Int) * 1001012623559 * 1001012623559 := rfl
  have hBridge8 : (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) = N3.frac (9702053831740583783089) (1002026272524472241826481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P07LogY ^ 2) = (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) := pow_two q11EdgeS000G020082P07LogY
  have hBridge10 : (q11EdgeS000G020082P07LogY ^ 2) = N3.frac (9702053831740583783089) (1002026272524472241826481) := hBridge9.trans hBridge8
  have hInt11 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1004056650829287914764813587064158766110912843361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9702053831740583783089 : Int) * (9702053831740583783089 : Int) * (1004056650829287914764813587064158766110912843361 : Int) = (94129848553992144021338675267692415002381921 : Int) * 1002026272524472241826481 * 1002026272524472241826481 := rfl
  have hBridge15 : (q11EdgeS000G020082P07LogP1 * (q11EdgeS000G020082P07LogY ^ 2)) = N3.frac (94129848553992144021338675267692415002381921) (1004056650829287914764813587064158766110912843361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1004056650829287914764813587064158766110912843361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1004056650829287914764813587064158766110912843361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94129848553992144021338675267692415002381921 : Int) * 1004056650829287914764813587064158766110912843361 = (94129848553992144021338675267692415002381921 : Int) * 1004056650829287914764813587064158766110912843361 := rfl
  have hBridge19 : (q11EdgeS000G020082P07LogP1 * (q11EdgeS000G020082P07LogY ^ 2)) = q11EdgeS000G020082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P07LogY ^ 2) 1 q11EdgeS000G020082P07LogP1 q11EdgeS000G020082P07LogP2 q11EdgeS000G020082P07LogP1_exact hBridge19
theorem q11EdgeS000G020082P07LogP3_exact : (q11EdgeS000G020082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G020082P07LogP3 := by
  have hBridge1 : q11EdgeS000G020082P07LogP3 = N3.frac (913252857844420330589842778422289275175356719244883933000199133969) (1006091143233876920227664801345805908259763792042301094879338999694842641) := rfl
  have hBridge2 : q11EdgeS000G020082P07LogP2 = N3.frac (94129848553992144021338675267692415002381921) (1004056650829287914764813587064158766110912843361) := rfl
  have hBridge3 : q11EdgeS000G020082P07LogY = N3.frac (-98499004217) (1001012623559) := rfl
  have hInt4 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98499004217 : Int) * (-98499004217 : Int) * (1002026272524472241826481 : Int) = (9702053831740583783089 : Int) * 1001012623559 * 1001012623559 := rfl
  have hBridge8 : (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) = N3.frac (9702053831740583783089) (1002026272524472241826481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P07LogY ^ 2) = (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) := pow_two q11EdgeS000G020082P07LogY
  have hBridge10 : (q11EdgeS000G020082P07LogY ^ 2) = N3.frac (9702053831740583783089) (1002026272524472241826481) := hBridge9.trans hBridge8
  have hInt11 : (1004056650829287914764813587064158766110912843361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1006091143233876920227664801345805908259763792042301094879338999694842641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94129848553992144021338675267692415002381921 : Int) * (9702053831740583783089 : Int) * (1006091143233876920227664801345805908259763792042301094879338999694842641 : Int) = (913252857844420330589842778422289275175356719244883933000199133969 : Int) * 1004056650829287914764813587064158766110912843361 * 1002026272524472241826481 := rfl
  have hBridge15 : (q11EdgeS000G020082P07LogP2 * (q11EdgeS000G020082P07LogY ^ 2)) = N3.frac (913252857844420330589842778422289275175356719244883933000199133969) (1006091143233876920227664801345805908259763792042301094879338999694842641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1006091143233876920227664801345805908259763792042301094879338999694842641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1006091143233876920227664801345805908259763792042301094879338999694842641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (913252857844420330589842778422289275175356719244883933000199133969 : Int) * 1006091143233876920227664801345805908259763792042301094879338999694842641 = (913252857844420330589842778422289275175356719244883933000199133969 : Int) * 1006091143233876920227664801345805908259763792042301094879338999694842641 := rfl
  have hBridge19 : (q11EdgeS000G020082P07LogP2 * (q11EdgeS000G020082P07LogY ^ 2)) = q11EdgeS000G020082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P07LogY ^ 2) 2 q11EdgeS000G020082P07LogP2 q11EdgeS000G020082P07LogP3 q11EdgeS000G020082P07LogP2_exact hBridge19
theorem q11EdgeS000G020082P07LogP4_exact : (q11EdgeS000G020082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G020082P07LogP4 := by
  have hBridge1 : q11EdgeS000G020082P07LogP4 = N3.frac (8860428388797496926752732156298145593646988624950695002318381125996819369664103547650241) (1008129758074526591856206981779217896554440393477851971410983808327465910153487763874421721776321) := rfl
  have hBridge2 : q11EdgeS000G020082P07LogP3 = N3.frac (913252857844420330589842778422289275175356719244883933000199133969) (1006091143233876920227664801345805908259763792042301094879338999694842641) := rfl
  have hBridge3 : q11EdgeS000G020082P07LogY = N3.frac (-98499004217) (1001012623559) := rfl
  have hInt4 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98499004217 : Int) * (-98499004217 : Int) * (1002026272524472241826481 : Int) = (9702053831740583783089 : Int) * 1001012623559 * 1001012623559 := rfl
  have hBridge8 : (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) = N3.frac (9702053831740583783089) (1002026272524472241826481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P07LogY ^ 2) = (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) := pow_two q11EdgeS000G020082P07LogY
  have hBridge10 : (q11EdgeS000G020082P07LogY ^ 2) = N3.frac (9702053831740583783089) (1002026272524472241826481) := hBridge9.trans hBridge8
  have hInt11 : (1006091143233876920227664801345805908259763792042301094879338999694842641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1008129758074526591856206981779217896554440393477851971410983808327465910153487763874421721776321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (913252857844420330589842778422289275175356719244883933000199133969 : Int) * (9702053831740583783089 : Int) * (1008129758074526591856206981779217896554440393477851971410983808327465910153487763874421721776321 : Int) = (8860428388797496926752732156298145593646988624950695002318381125996819369664103547650241 : Int) * 1006091143233876920227664801345805908259763792042301094879338999694842641 * 1002026272524472241826481 := rfl
  have hBridge15 : (q11EdgeS000G020082P07LogP3 * (q11EdgeS000G020082P07LogY ^ 2)) = N3.frac (8860428388797496926752732156298145593646988624950695002318381125996819369664103547650241) (1008129758074526591856206981779217896554440393477851971410983808327465910153487763874421721776321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1008129758074526591856206981779217896554440393477851971410983808327465910153487763874421721776321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1008129758074526591856206981779217896554440393477851971410983808327465910153487763874421721776321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8860428388797496926752732156298145593646988624950695002318381125996819369664103547650241 : Int) * 1008129758074526591856206981779217896554440393477851971410983808327465910153487763874421721776321 = (8860428388797496926752732156298145593646988624950695002318381125996819369664103547650241 : Int) * 1008129758074526591856206981779217896554440393477851971410983808327465910153487763874421721776321 := rfl
  have hBridge19 : (q11EdgeS000G020082P07LogP3 * (q11EdgeS000G020082P07LogY ^ 2)) = q11EdgeS000G020082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P07LogY ^ 2) 3 q11EdgeS000G020082P07LogP3 q11EdgeS000G020082P07LogP4 q11EdgeS000G020082P07LogP3_exact hBridge19
theorem q11EdgeS000G020082P07LogP5_exact : (q11EdgeS000G020082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G020082P07LogP5 := by
  have hBridge1 : q11EdgeS000G020082P07LogP5 = N3.frac (85964353200395802117376894628277703747416556351854715193614139366112287379197481062627945910645912456382574449) (1010172503704415853271875539240711673617629932463908443511259943464888406310128108472299808402209673079113514640776556401) := rfl
  have hBridge2 : q11EdgeS000G020082P07LogP4 = N3.frac (8860428388797496926752732156298145593646988624950695002318381125996819369664103547650241) (1008129758074526591856206981779217896554440393477851971410983808327465910153487763874421721776321) := rfl
  have hBridge3 : q11EdgeS000G020082P07LogY = N3.frac (-98499004217) (1001012623559) := rfl
  have hInt4 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98499004217 : Int) * (-98499004217 : Int) * (1002026272524472241826481 : Int) = (9702053831740583783089 : Int) * 1001012623559 * 1001012623559 := rfl
  have hBridge8 : (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) = N3.frac (9702053831740583783089) (1002026272524472241826481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P07LogY ^ 2) = (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) := pow_two q11EdgeS000G020082P07LogY
  have hBridge10 : (q11EdgeS000G020082P07LogY ^ 2) = N3.frac (9702053831740583783089) (1002026272524472241826481) := hBridge9.trans hBridge8
  have hInt11 : (1008129758074526591856206981779217896554440393477851971410983808327465910153487763874421721776321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1010172503704415853271875539240711673617629932463908443511259943464888406310128108472299808402209673079113514640776556401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8860428388797496926752732156298145593646988624950695002318381125996819369664103547650241 : Int) * (9702053831740583783089 : Int) * (1010172503704415853271875539240711673617629932463908443511259943464888406310128108472299808402209673079113514640776556401 : Int) = (85964353200395802117376894628277703747416556351854715193614139366112287379197481062627945910645912456382574449 : Int) * 1008129758074526591856206981779217896554440393477851971410983808327465910153487763874421721776321 * 1002026272524472241826481 := rfl
  have hBridge15 : (q11EdgeS000G020082P07LogP4 * (q11EdgeS000G020082P07LogY ^ 2)) = N3.frac (85964353200395802117376894628277703747416556351854715193614139366112287379197481062627945910645912456382574449) (1010172503704415853271875539240711673617629932463908443511259943464888406310128108472299808402209673079113514640776556401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1010172503704415853271875539240711673617629932463908443511259943464888406310128108472299808402209673079113514640776556401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1010172503704415853271875539240711673617629932463908443511259943464888406310128108472299808402209673079113514640776556401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85964353200395802117376894628277703747416556351854715193614139366112287379197481062627945910645912456382574449 : Int) * 1010172503704415853271875539240711673617629932463908443511259943464888406310128108472299808402209673079113514640776556401 = (85964353200395802117376894628277703747416556351854715193614139366112287379197481062627945910645912456382574449 : Int) * 1010172503704415853271875539240711673617629932463908443511259943464888406310128108472299808402209673079113514640776556401 := rfl
  have hBridge19 : (q11EdgeS000G020082P07LogP4 * (q11EdgeS000G020082P07LogY ^ 2)) = q11EdgeS000G020082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P07LogY ^ 2) 4 q11EdgeS000G020082P07LogP4 q11EdgeS000G020082P07LogP5 q11EdgeS000G020082P07LogP4_exact hBridge19
theorem q11EdgeS000G020082P07LogP6_exact : (q11EdgeS000G020082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G020082P07LogP6 := by
  have hBridge1 : q11EdgeS000G020082P07LogP6 = N3.frac (834030782361001008553162519863406633623554681144071168913027285132547035769792189042872633156223398550536593841045279808337609692961) (1012219388493649445041040614228917094108606932146723524712107508372928818255151900982106057262739591432675230680061440128624974281719013751854881) := rfl
  have hBridge2 : q11EdgeS000G020082P07LogP5 = N3.frac (85964353200395802117376894628277703747416556351854715193614139366112287379197481062627945910645912456382574449) (1010172503704415853271875539240711673617629932463908443511259943464888406310128108472299808402209673079113514640776556401) := rfl
  have hBridge3 : q11EdgeS000G020082P07LogY = N3.frac (-98499004217) (1001012623559) := rfl
  have hInt4 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98499004217 : Int) * (-98499004217 : Int) * (1002026272524472241826481 : Int) = (9702053831740583783089 : Int) * 1001012623559 * 1001012623559 := rfl
  have hBridge8 : (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) = N3.frac (9702053831740583783089) (1002026272524472241826481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P07LogY ^ 2) = (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) := pow_two q11EdgeS000G020082P07LogY
  have hBridge10 : (q11EdgeS000G020082P07LogY ^ 2) = N3.frac (9702053831740583783089) (1002026272524472241826481) := hBridge9.trans hBridge8
  have hInt11 : (1010172503704415853271875539240711673617629932463908443511259943464888406310128108472299808402209673079113514640776556401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1012219388493649445041040614228917094108606932146723524712107508372928818255151900982106057262739591432675230680061440128624974281719013751854881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85964353200395802117376894628277703747416556351854715193614139366112287379197481062627945910645912456382574449 : Int) * (9702053831740583783089 : Int) * (1012219388493649445041040614228917094108606932146723524712107508372928818255151900982106057262739591432675230680061440128624974281719013751854881 : Int) = (834030782361001008553162519863406633623554681144071168913027285132547035769792189042872633156223398550536593841045279808337609692961 : Int) * 1010172503704415853271875539240711673617629932463908443511259943464888406310128108472299808402209673079113514640776556401 * 1002026272524472241826481 := rfl
  have hBridge15 : (q11EdgeS000G020082P07LogP5 * (q11EdgeS000G020082P07LogY ^ 2)) = N3.frac (834030782361001008553162519863406633623554681144071168913027285132547035769792189042872633156223398550536593841045279808337609692961) (1012219388493649445041040614228917094108606932146723524712107508372928818255151900982106057262739591432675230680061440128624974281719013751854881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1012219388493649445041040614228917094108606932146723524712107508372928818255151900982106057262739591432675230680061440128624974281719013751854881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1012219388493649445041040614228917094108606932146723524712107508372928818255151900982106057262739591432675230680061440128624974281719013751854881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (834030782361001008553162519863406633623554681144071168913027285132547035769792189042872633156223398550536593841045279808337609692961 : Int) * 1012219388493649445041040614228917094108606932146723524712107508372928818255151900982106057262739591432675230680061440128624974281719013751854881 = (834030782361001008553162519863406633623554681144071168913027285132547035769792189042872633156223398550536593841045279808337609692961 : Int) * 1012219388493649445041040614228917094108606932146723524712107508372928818255151900982106057262739591432675230680061440128624974281719013751854881 := rfl
  have hBridge19 : (q11EdgeS000G020082P07LogP5 * (q11EdgeS000G020082P07LogY ^ 2)) = q11EdgeS000G020082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P07LogY ^ 2) 5 q11EdgeS000G020082P07LogP5 q11EdgeS000G020082P07LogP6 q11EdgeS000G020082P07LogP5_exact hBridge19
def q11EdgeS000G020082P07LogPositive : QI := ⟨((545038442685 : Rat) / 1099511627776), ((8516225667 : Rat) / 17179869184)⟩
theorem q11EdgeS000G020082P07LogPositive_exact : logPos q11EdgeS000G020082P07LogArgument q11EdgeS000G020082P07LogK = q11EdgeS000G020082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G020082P07LogArgument q11EdgeS000G020082P07LogK q11EdgeS000G020082P07LogDown q11EdgeS000G020082P07LogUp q11EdgeS000G020082P07LogY q11EdgeS000G020082P07LogH0 q11EdgeS000G020082P07LogP6 q11EdgeS000G020082P07LogPositive
    q11EdgeS000G020082P07LogDown_exact q11EdgeS000G020082P07LogUp_exact q11EdgeS000G020082P07LogY_exact q11EdgeS000G020082P07LogH0_exact q11EdgeS000G020082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P07LogDown = N3.frac (451256809671) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G020082P07LogUp = N3.frac (902513619343) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082P07LogY = N3.frac (-98499004217) (1001012623559) := rfl
  have hBridge7 : q11EdgeS000G020082P07LogH0 = N3.frac (3511610785202946495265096140552541112505743293384369281998733479590470204471527305374274632709599452621853764925262633307308) (3500247725335800931587048743469065949085087715987442756766515704105838327864593895856518836113656517219128328230290767929465) := rfl
  have hBridge8 : q11EdgeS000G020082P07LogP6 = N3.frac (834030782361001008553162519863406633623554681144071168913027285132547035769792189042872633156223398550536593841045279808337609692961) (1012219388493649445041040614228917094108606932146723524712107508372928818255151900982106057262739591432675230680061440128624974281719013751854881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (451256809671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451256809670 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G020082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1001012623559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001012623558 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-98499004217 : Int) * 1 < (0 : Int) * 1001012623559 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98499004216 rfl
  have hBridge16 : q11EdgeS000G020082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G020082P07LogY) = N3.frac (98499004217) (1001012623559) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-98499004217) (1001012623559))
  have hInt18 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3500247725335800931587048743469065949085087715987442756766515704105838327864593895856518836113656517219128328230290767929465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3503792158644812124796507936285984072652855970304233142250181384570159372784834749797430739570832465810098306740901045138490577909265935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-98499004217 : Int) * (3511610785202946495265096140552541112505743293384369281998733479590470204471527305374274632709599452621853764925262633307308 : Int) * (3503792158644812124796507936285984072652855970304233142250181384570159372784834749797430739570832465810098306740901045138490577909265935 : Int) = (-345890165540167708037942075281195171750769080091786458109478511194840808103253820308491323810578962620180865697730770807969055348917836 : Int) * 1001012623559 * 3500247725335800931587048743469065949085087715987442756766515704105838327864593895856518836113656517219128328230290767929465 := rfl
  have hBridge22 : (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogH0) = N3.frac (-345890165540167708037942075281195171750769080091786458109478511194840808103253820308491323810578962620180865697730770807969055348917836) (3503792158644812124796507936285984072652855970304233142250181384570159372784834749797430739570832465810098306740901045138490577909265935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3503792158644812124796507936285984072652855970304233142250181384570159372784834749797430739570832465810098306740901045138490577909265935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3503792158644812124796507936285984072652855970304233142250181384570159372784834749797430739570832465810098306740901045138490577909265935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-345890165540167708037942075281195171750769080091786458109478511194840808103253820308491323810578962620180865697730770807969055348917836 : Int) * (3503792158644812124796507936285984072652855970304233142250181384570159372784834749797430739570832465810098306740901045138490577909265935 : Int) = (-691780331080335416075884150562390343501538160183572916218957022389681616206507640616982647621157925240361731395461541615938110697835672 : Int) * 1 * 3503792158644812124796507936285984072652855970304233142250181384570159372784834749797430739570832465810098306740901045138490577909265935 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogH0)) = N3.frac (-691780331080335416075884150562390343501538160183572916218957022389681616206507640616982647621157925240361731395461541615938110697835672) (3503792158644812124796507936285984072652855970304233142250181384570159372784834749797430739570832465810098306740901045138490577909265935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1012219388493649445041040614228917094108606932146723524712107508372928818255151900982106057262739591432675230680061440128624974281719013751854881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1013244385693314687990976447676761126177159127630886011397890507128448035734347097070164173093760444595841992181043829934466687920952451528198254232449741479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98499004217 : Int) * (834030782361001008553162519863406633623554681144071168913027285132547035769792189042872633156223398550536593841045279808337609692961 : Int) * (1013244385693314687990976447676761126177159127630886011397890507128448035734347097070164173093760444595841992181043829934466687920952451528198254232449741479 : Int) = (82151201548884047557819208112712036269272286528539956451312393864506811880239610669747572687048742553623375644361935243529391168906665614216537 : Int) * 1001012623559 * 1012219388493649445041040614228917094108606932146723524712107508372928818255151900982106057262739591432675230680061440128624974281719013751854881 := rfl
  have hBridge32 : ((-q11EdgeS000G020082P07LogY) * q11EdgeS000G020082P07LogP6) = N3.frac (82151201548884047557819208112712036269272286528539956451312393864506811880239610669747572687048742553623375644361935243529391168906665614216537) (1013244385693314687990976447676761126177159127630886011397890507128448035734347097070164173093760444595841992181043829934466687920952451528198254232449741479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1001012623559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-98499004217 : Int) * (-98499004217 : Int) * (1002026272524472241826481 : Int) = (9702053831740583783089 : Int) * 1001012623559 * 1001012623559 := rfl
  have hBridge37 : (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) = N3.frac (9702053831740583783089) (1002026272524472241826481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G020082P07LogY ^ 2) = (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogY) := pow_two q11EdgeS000G020082P07LogY
  have hBridge39 : (q11EdgeS000G020082P07LogY ^ 2) = N3.frac (9702053831740583783089) (1002026272524472241826481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1002026272524472241826481 - (9702053831740583783089 : Int) * 1) * (1002026272524472241826481 : Int) = (992324218692731658043392 : Int) * 1 * 1002026272524472241826481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G020082P07LogY ^ 2)) = N3.frac (992324218692731658043392) (1002026272524472241826481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1013244385693314687990976447676761126177159127630886011397890507128448035734347097070164173093760444595841992181043829934466687920952451528198254232449741479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1002026272524472241826481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1003433713214699244731044569310962918409356036762050842885338215906118312143325718795009560184951484002971612084301308444584158026840112469271912805803491328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (992324218692731658043392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (82151201548884047557819208112712036269272286528539956451312393864506811880239610669747572687048742553623375644361935243529391168906665614216537 : Int) * 1002026272524472241826481 * (1003433713214699244731044569310962918409356036762050842885338215906118312143325718795009560184951484002971612084301308444584158026840112469271912805803491328 : Int) = (82151201548884047557819208112712036269272286528539956451312393864506811880239610669747572687048742553623375644361935243529391168906665614216537 : Int) * 1013244385693314687990976447676761126177159127630886011397890507128448035734347097070164173093760444595841992181043829934466687920952451528198254232449741479 * (992324218692731658043392 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G020082P07LogY) * q11EdgeS000G020082P07LogP6) / ((1 : Rat) - (q11EdgeS000G020082P07LogY ^ 2))) = N3.frac (82151201548884047557819208112712036269272286528539956451312393864506811880239610669747572687048742553623375644361935243529391168906665614216537) (1003433713214699244731044569310962918409356036762050842885338215906118312143325718795009560184951484002971612084301308444584158026840112469271912805803491328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1003433713214699244731044569310962918409356036762050842885338215906118312143325718795009560184951484002971612084301308444584158026840112469271912805803491328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (501716856607349622365522284655481459204678018381025421442669107953059156071662859397504780092475742001485806042150654222292079013420056234635956402901745664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (82151201548884047557819208112712036269272286528539956451312393864506811880239610669747572687048742553623375644361935243529391168906665614216537 : Int) * (501716856607349622365522284655481459204678018381025421442669107953059156071662859397504780092475742001485806042150654222292079013420056234635956402901745664 : Int) = (82151201548884047557819208112712036269272286528539956451312393864506811880239610669747572687048742553623375644361935243529391168906665614216537 : Int) * 1 * 1003433713214699244731044569310962918409356036762050842885338215906118312143325718795009560184951484002971612084301308444584158026840112469271912805803491328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G020082P07LogY) * q11EdgeS000G020082P07LogP6) / ((1 : Rat) - (q11EdgeS000G020082P07LogY ^ 2)))) = N3.frac (82151201548884047557819208112712036269272286528539956451312393864506811880239610669747572687048742553623375644361935243529391168906665614216537) (501716856607349622365522284655481459204678018381025421442669107953059156071662859397504780092475742001485806042150654222292079013420056234635956402901745664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G020082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G020082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G020082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G020082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902513619343 : Int) * 549755813888 - (451256809671 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G020082P07LogUp - q11EdgeS000G020082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902513619342 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (451256809671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (902513619342 : Int) = (1 : Int) * 1099511627776 * (451256809671 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G020082P07LogUp - q11EdgeS000G020082P07LogDown) / q11EdgeS000G020082P07LogDown) = N3.frac (1) (902513619342) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3503792158644812124796507936285984072652855970304233142250181384570159372784834749797430739570832465810098306740901045138490577909265935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (501716856607349622365522284655481459204678018381025421442669107953059156071662859397504780092475742001485806042150654222292079013420056234635956402901745664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (193160989793829604610726079592360361793801037076694787255427606561927775087590200868039340335603160670572035326228001875582450420166721650334843215117172080640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-691780331080335416075884150562390343501538160183572916218957022389681616206507640616982647621157925240361731395461541615938110697835672 : Int) * 501716856607349622365522284655481459204678018381025421442669107953059156071662859397504780092475742001485806042150654222292079013420056234635956402901745664 - (82151201548884047557819208112712036269272286528539956451312393864506811880239610669747572687048742553623375644361935243529391168906665614216537 : Int) * 3503792158644812124796507936285984072652855970304233142250181384570159372784834749797430739570832465810098306740901045138490577909265935) * (193160989793829604610726079592360361793801037076694787255427606561927775087590200868039340335603160670572035326228001875582450420166721650334843215117172080640 : Int) = (-38137243141492354472945975050866607819305966176160115806558534465533093393994450244166065377048875615714014522622063801538009660745641669644613764900621226713 : Int) * 3503792158644812124796507936285984072652855970304233142250181384570159372784834749797430739570832465810098306740901045138490577909265935 * 501716856607349622365522284655481459204678018381025421442669107953059156071662859397504780092475742001485806042150654222292079013420056234635956402901745664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P07LogY) * q11EdgeS000G020082P07LogP6) / ((1 : Rat) - (q11EdgeS000G020082P07LogY ^ 2))))) = N3.frac (-38137243141492354472945975050866607819305966176160115806558534465533093393994450244166065377048875615714014522622063801538009660745641669644613764900621226713) (193160989793829604610726079592360361793801037076694787255427606561927775087590200868039340335603160670572035326228001875582450420166721650334843215117172080640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G020082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (193160989793829604610726079592360361793801037076694787255427606561927775087590200868039340335603160670572035326228001875582450420166721650334843215117172080640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (18421267489798508130142791709171329669361213405293921208899269729798104771384258353046354325828853671128467114088821590002293626801178135903820344459264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-38137243141492354472945975050866607819305966176160115806558534465533093393994450244166065377048875615714014522622063801538009660745641669644613764900621226713 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 193160989793829604610726079592360361793801037076694787255427606561927775087590200868039340335603160670572035326228001875582450420166721650334843215117172080640) * (18421267489798508130142791709171329669361213405293921208899269729798104771384258353046354325828853671128467114088821590002293626801178135903820344459264000000000000000000000 : Int) = (9131598694636250263299341369835024926779037110197287231320038082735828270016225631387332421072595521214273564683902670163046813125172434782528445875476516370994244366073463 : Int) * 193160989793829604610726079592360361793801037076694787255427606561927775087590200868039340335603160670572035326228001875582450420166721650334843215117172080640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P07LogY) * q11EdgeS000G020082P07LogP6) / ((1 : Rat) - (q11EdgeS000G020082P07LogY ^ 2))))) + ((q11EdgeS000G020082P07LogK : Rat) * L2.lo)) = N3.frac (9131598694636250263299341369835024926779037110197287231320038082735828270016225631387332421072595521214273564683902670163046813125172434782528445875476516370994244366073463) (18421267489798508130142791709171329669361213405293921208899269729798104771384258353046354325828853671128467114088821590002293626801178135903820344459264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3503792158644812124796507936285984072652855970304233142250181384570159372784834749797430739570832465810098306740901045138490577909265935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (501716856607349622365522284655481459204678018381025421442669107953059156071662859397504780092475742001485806042150654222292079013420056234635956402901745664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (193160989793829604610726079592360361793801037076694787255427606561927775087590200868039340335603160670572035326228001875582450420166721650334843215117172080640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-691780331080335416075884150562390343501538160183572916218957022389681616206507640616982647621157925240361731395461541615938110697835672 : Int) * 501716856607349622365522284655481459204678018381025421442669107953059156071662859397504780092475742001485806042150654222292079013420056234635956402901745664 + (82151201548884047557819208112712036269272286528539956451312393864506811880239610669747572687048742553623375644361935243529391168906665614216537 : Int) * 3503792158644812124796507936285984072652855970304233142250181384570159372784834749797430739570832465810098306740901045138490577909265935) * (193160989793829604610726079592360361793801037076694787255427606561927775087590200868039340335603160670572035326228001875582450420166721650334843215117172080640 : Int) = (-38137243141429098047753334334247087029059177908232776145931558699065582850718779999018280876833169984744986990855773802291850970608124038444555632377674493223 : Int) * 3503792158644812124796507936285984072652855970304233142250181384570159372784834749797430739570832465810098306740901045138490577909265935 * 501716856607349622365522284655481459204678018381025421442669107953059156071662859397504780092475742001485806042150654222292079013420056234635956402901745664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P07LogY) * q11EdgeS000G020082P07LogP6) / ((1 : Rat) - (q11EdgeS000G020082P07LogY ^ 2))))) = N3.frac (-38137243141429098047753334334247087029059177908232776145931558699065582850718779999018280876833169984744986990855773802291850970608124038444555632377674493223) (193160989793829604610726079592360361793801037076694787255427606561927775087590200868039340335603160670572035326228001875582450420166721650334843215117172080640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (193160989793829604610726079592360361793801037076694787255427606561927775087590200868039340335603160670572035326228001875582450420166721650334843215117172080640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902513619342 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (64386996597943201536908693197453453931267012358898262418475868853975925029196733622679780111867720223524011775409333958527483473388907216778281071705724026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-38137243141429098047753334334247087029059177908232776145931558699065582850718779999018280876833169984744986990855773802291850970608124038444555632377674493223 : Int) * 902513619342 + (1 : Int) * 193160989793829604610726079592360361793801037076694787255427606561927775087590200868039340335603160670572035326228001875582450420166721650334843215117172080640) * (64386996597943201536908693197453453931267012358898262418475868853975925029196733622679780111867720223524011775409333958527483473388907216778281071705724026880 : Int) = (-12712414380405024159996660663090645496838498101937285539116362394129659018877000937042271461722965129012622598060549618250186074246834653061728619403204153101 : Int) * 193160989793829604610726079592360361793801037076694787255427606561927775087590200868039340335603160670572035326228001875582450420166721650334843215117172080640 * 902513619342 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P07LogY) * q11EdgeS000G020082P07LogP6) / ((1 : Rat) - (q11EdgeS000G020082P07LogY ^ 2))))) + ((q11EdgeS000G020082P07LogUp - q11EdgeS000G020082P07LogDown) / q11EdgeS000G020082P07LogDown)) = N3.frac (-12712414380405024159996660663090645496838498101937285539116362394129659018877000937042271461722965129012622598060549618250186074246834653061728619403204153101) (64386996597943201536908693197453453931267012358898262418475868853975925029196733622679780111867720223524011775409333958527483473388907216778281071705724026880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G020082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (64386996597943201536908693197453453931267012358898262418475868853975925029196733622679780111867720223524011775409333958527483473388907216778281071705724026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6140422496599502710047597236390443223120404468431307069633089909932701590461419451015451441942951223709489038029607196667431208933726045301273448153088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12712414380405024159996660663090645496838498101937285539116362394129659018877000937042271461722965129012622598060549618250186074246834653061728619403204153101 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 64386996597943201536908693197453453931267012358898262418475868853975925029196733622679780111867720223524011775409333958527483473388907216778281071705724026880) * (6140422496599502710047597236390443223120404468431307069633089909932701590461419451015451441942951223709489038029607196667431208933726045301273448153088000000000000000000000 : Int) = (3043866231554231311608723189466788352636456620488577719042766915850602778282935241577695642298181840326689632491935010596812350734926027364103184818725971392397926680854659 : Int) * 64386996597943201536908693197453453931267012358898262418475868853975925029196733622679780111867720223524011775409333958527483473388907216778281071705724026880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P07LogY) * q11EdgeS000G020082P07LogP6) / ((1 : Rat) - (q11EdgeS000G020082P07LogY ^ 2))))) + ((q11EdgeS000G020082P07LogUp - q11EdgeS000G020082P07LogDown) / q11EdgeS000G020082P07LogDown)) + ((q11EdgeS000G020082P07LogK : Rat) * L2.hi)) = N3.frac (3043866231554231311608723189466788352636456620488577719042766915850602778282935241577695642298181840326689632491935010596812350734926027364103184818725971392397926680854659) (6140422496599502710047597236390443223120404468431307069633089909932701590461419451015451441942951223709489038029607196667431208933726045301273448153088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (18421267489798508130142791709171329669361213405293921208899269729798104771384258353046354325828853671128467114088821590002293626801178135903820344459264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545038442685 : Int) * 18421267489798508130142791709171329669361213405293921208899269729798104771384258353046354325828853671128467114088821590002293626801178135903820344459264000000000000000000000 ≤ (9131598694636250263299341369835024926779037110197287231320038082735828270016225631387332421072595521214273564683902670163046813125172434782528445875476516370994244366073463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13102291527828922050934926980982592543585821812564784992260940501394173430291340073477068644948204756756309593668744893132916092133526603471178933449953934468550532727308288 rfl
  have hInt115 : (9131598694636250263299341369835024926779037110197287231320038082735828270016225631387332421072595521214273564683902670163046813125172434782528445875476516370994244366073463 : Int) * 1099511627776 < ((545038442685 : Int)+1) * 18421267489798508130142791709171329669361213405293921208899269729798104771384258353046354325828853671128467114088821590002293626801178135903820344459264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5318975961969586079207864728188737125775391592729136216638329228403931341092918279569285680880648914372157520420076696869377534667651532432641411009310065531449467272691711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P07LogY) * q11EdgeS000G020082P07LogP6) / ((1 : Rat) - (q11EdgeS000G020082P07LogY ^ 2))))) + ((q11EdgeS000G020082P07LogK : Rat) * L2.lo))) = N3.frac (545038442685) 1099511627776 := root129_rdn_cert (545038442685 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6140422496599502710047597236390443223120404468431307069633089909932701590461419451015451441942951223709489038029607196667431208933726045301273448153088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545038442688 : Int)-1) * 6140422496599502710047597236390443223120404468431307069633089909932701590461419451015451441942951223709489038029607196667431208933726045301273448153088000000000000000000000 < (3043866231554231311608723189466788352636456620488577719042766915850602778282935241577695642298181840326689632491935010596812350734926027364103184818725971392397926680854659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1778293624356213883174739678949795786852301211085051212282708540878038413335795347521024355420980846595857223360514623439780718756917451161444402074797596794006971963408383 rfl
  have hInt119 : (3043866231554231311608723189466788352636456620488577719042766915850602778282935241577695642298181840326689632491935010596812350734926027364103184818725971392397926680854659 : Int) * 1099511627776 ≤ (545038442688 : Int) * 6140422496599502710047597236390443223120404468431307069633089909932701590461419451015451441942951223709489038029607196667431208933726045301273448153088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4362128872243288826872857557440647436268103257346255857350381369054663177125624103494427086521970377113631814669092573227650490176808594139829046078290403205993028036591616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P07LogY) * q11EdgeS000G020082P07LogP6) / ((1 : Rat) - (q11EdgeS000G020082P07LogY ^ 2))))) + ((q11EdgeS000G020082P07LogUp - q11EdgeS000G020082P07LogDown) / q11EdgeS000G020082P07LogDown)) + ((q11EdgeS000G020082P07LogK : Rat) * L2.hi))) = N3.frac (545038442688) 1099511627776 := root129_rup_cert (545038442688 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G020082P07LogPositive.lo = N3.frac (545038442685) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G020082P07LogPositive.hi = N3.frac (8516225667) (17179869184) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545038442685 : Int) * 1099511627776 = (545038442685 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P07LogY) * q11EdgeS000G020082P07LogP6) / ((1 : Rat) - (q11EdgeS000G020082P07LogY ^ 2))))) + ((q11EdgeS000G020082P07LogK : Rat) * L2.lo))) = q11EdgeS000G020082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545038442688 : Int) * 17179869184 = (8516225667 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G020082P07LogY * q11EdgeS000G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P07LogY) * q11EdgeS000G020082P07LogP6) / ((1 : Rat) - (q11EdgeS000G020082P07LogY ^ 2))))) + ((q11EdgeS000G020082P07LogUp - q11EdgeS000G020082P07LogDown) / q11EdgeS000G020082P07LogDown)) + ((q11EdgeS000G020082P07LogK : Rat) * L2.hi))) = q11EdgeS000G020082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G020082P07LogValue : QI := ⟨((545038442685 : Rat) / 1099511627776), ((8516225667 : Rat) / 17179869184)⟩
theorem q11EdgeS000G020082P07LogValue_exact : logI q11EdgeS000G020082P07LogArgument = q11EdgeS000G020082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G020082P07LogArgument q11EdgeS000G020082P07LogK q11EdgeS000G020082P07LogPositive q11EdgeS000G020082P07LogValue q11EdgeS000G020082P07LogK_exact q11EdgeS000G020082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P07LogArgument = N3.frac (641591662284229053833950198192900505509609) (390818198111882637245220043775024062890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390818198111882637245220043775024062890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390818198111882637245220043775024062890624 rfl
  have hInt7 : (0 : Int) * 390818198111882637245220043775024062890625 < (641591662284229053833950198192900505509609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641591662284229053833950198192900505509608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G020082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082P07LogPositive.lo = N3.frac (545038442685) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G020082P07LogPositive.hi = N3.frac (8516225667) (17179869184) := rfl
  have hBridge11 : q11EdgeS000G020082P07LogValue.lo = N3.frac (545038442685) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G020082P07LogValue.hi = N3.frac (8516225667) (17179869184) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (545038442685 : Int) * 1099511627776 = (545038442685 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G020082P07LogPositive.lo = q11EdgeS000G020082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8516225667 : Int) * 17179869184 = (8516225667 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS000G020082P07LogPositive.hi = q11EdgeS000G020082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G020082P07AtanMagnitude : Rat := ((800677931378072491603 : Rat) / 22505832318750000000)
def q11EdgeS000G020082P07AtanReduced : Rat := ((22505832318750000000 : Rat) / 800677931378072491603)
def q11EdgeS000G020082P07AtanRatio : Rat := ((22505832318750000000 : Rat) / 800677931378072491603)
def q11EdgeS000G020082P07AtanDown : Rat := ((7726397643 : Rat) / 274877906944)
def q11EdgeS000G020082P07AtanUp : Rat := ((30905590573 : Rat) / 1099511627776)
def q11EdgeS000G020082P07AtanIndex : Nat := 0
theorem q11EdgeS000G020082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G020082P07AtanArgument = q11EdgeS000G020082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G020082P07AtanArgument = N3.frac (800677931378072491603) (22505832318750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22505832318750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22505832318749999999 rfl
  have hInt5 : (0 : Int) * 22505832318750000000 ≤ (800677931378072491603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800677931378072491603 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G020082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G020082P07AtanMagnitude = N3.frac (800677931378072491603) (22505832318750000000) := rfl
  have hInt8 : (22505832318750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22505832318750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800677931378072491603 : Int) * 22505832318750000000 = (800677931378072491603 : Int) * 22505832318750000000 := rfl
  have hBridge11 : q11EdgeS000G020082P07AtanArgument = q11EdgeS000G020082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G020082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G020082P07AtanMagnitude = q11EdgeS000G020082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G020082P07AtanMagnitude = N3.frac (800677931378072491603) (22505832318750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22505832318750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22505832318749999999 rfl
  have hInt5 : (1 : Int) * 22505832318750000000 < (800677931378072491603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778172099059322491602 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G020082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (22505832318750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (800677931378072491603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800677931378072491603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 22505832318750000000 * (800677931378072491603 : Int) = (22505832318750000000 : Int) * 1 * (800677931378072491603 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G020082P07AtanMagnitude) = N3.frac (22505832318750000000) (800677931378072491603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G020082P07AtanReduced = N3.frac (22505832318750000000) (800677931378072491603) := rfl
  have hInt14 : (800677931378072491603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (800677931378072491603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (22505832318750000000 : Int) * 800677931378072491603 = (22505832318750000000 : Int) * 800677931378072491603 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G020082P07AtanMagnitude) = q11EdgeS000G020082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G020082P07AtanIndex_exact : atIdx q11EdgeS000G020082P07AtanReduced = q11EdgeS000G020082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G020082P07AtanReduced = N3.frac (22505832318750000000) (800677931378072491603) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (800677931378072491603 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800677931378072491602 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (22505832318750000000 : Int) * 8 < (1 : Int) * 800677931378072491603 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 620631272828072491602 rfl
  have hBridge13 : q11EdgeS000G020082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G020082P07AtanIndex]
theorem q11EdgeS000G020082P07AtanRatio_exact : (q11EdgeS000G020082P07AtanReduced - (q11EdgeS000G020082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G020082P07AtanReduced * ((q11EdgeS000G020082P07AtanIndex : Rat) / 4)) = q11EdgeS000G020082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G020082P07AtanReduced = N3.frac (22505832318750000000) (800677931378072491603) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G020082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G020082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G020082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G020082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (800677931378072491603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800677931378072491603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((22505832318750000000 : Int) * 1 - (0 : Int) * 800677931378072491603) * (800677931378072491603 : Int) = (22505832318750000000 : Int) * 800677931378072491603 * 1 := rfl
  have hBridge16 : (q11EdgeS000G020082P07AtanReduced - ((q11EdgeS000G020082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (22505832318750000000) (800677931378072491603) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (800677931378072491603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22505832318750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 800677931378072491603 * 1 := rfl
  have hBridge22 : (q11EdgeS000G020082P07AtanReduced * ((q11EdgeS000G020082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G020082P07AtanReduced * ((q11EdgeS000G020082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (800677931378072491603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800677931378072491603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (22505832318750000000 : Int) * 1 * (800677931378072491603 : Int) = (22505832318750000000 : Int) * 800677931378072491603 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082P07AtanReduced - ((q11EdgeS000G020082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082P07AtanReduced * ((q11EdgeS000G020082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (22505832318750000000) (800677931378072491603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G020082P07AtanRatio = N3.frac (22505832318750000000) (800677931378072491603) := rfl
  have hInt35 : (800677931378072491603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (800677931378072491603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (22505832318750000000 : Int) * 800677931378072491603 = (22505832318750000000 : Int) * 800677931378072491603 := rfl
  have hBridge38 : ((q11EdgeS000G020082P07AtanReduced - ((q11EdgeS000G020082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082P07AtanReduced * ((q11EdgeS000G020082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G020082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G020082P07AtanDown_exact : rdn q11EdgeS000G020082P07AtanRatio = q11EdgeS000G020082P07AtanDown := by
  have hBridge1 : q11EdgeS000G020082P07AtanRatio = N3.frac (22505832318750000000) (800677931378072491603) := rfl
  have hInt2 : 0 < (800677931378072491603 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30905590572 : Int) * 800677931378072491603 ≤ (22505832318750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35900821581774033084 rfl
  have hInt4 : (22505832318750000000 : Int) * 1099511627776 < ((30905590572 : Int)+1) * 800677931378072491603 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 764777109796298458518 rfl
  have hBridge5 : (rdn q11EdgeS000G020082P07AtanRatio) = N3.frac (30905590572) 1099511627776 := root129_rdn_cert (30905590572 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082P07AtanDown = N3.frac (7726397643) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30905590572 : Int) * 274877906944 = (7726397643 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G020082P07AtanRatio) = q11EdgeS000G020082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G020082P07AtanUp_exact : rup q11EdgeS000G020082P07AtanRatio = q11EdgeS000G020082P07AtanUp := by
  have hBridge1 : q11EdgeS000G020082P07AtanRatio = N3.frac (22505832318750000000) (800677931378072491603) := rfl
  have hInt2 : 0 < (800677931378072491603 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30905590573 : Int)-1) * 800677931378072491603 < (22505832318750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35900821581774033083 rfl
  have hInt4 : (22505832318750000000 : Int) * 1099511627776 ≤ (30905590573 : Int) * 800677931378072491603 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764777109796298458519 rfl
  have hBridge5 : (rup q11EdgeS000G020082P07AtanRatio) = N3.frac (30905590573) 1099511627776 := root129_rup_cert (30905590573 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082P07AtanUp = N3.frac (30905590573) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30905590573 : Int) * 1099511627776 = (30905590573 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G020082P07AtanRatio) = q11EdgeS000G020082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G020082P07AtanH0 : Rat := ((947861196010548865920062642904052792224459719427698623787105656834598537798004984556385753627613383494235829799197397 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G020082P07AtanH1 : Rat := ((12542196501532726533906301947995691969036532325683229745319804871680764717469303749025673436361 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G020082P07AtanH2 : Rat := ((33195921206793462803441955407979302843140163547807173860518079053407717 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G020082P07AtanH3 : Rat := ((62760332783927660233478524561497888239495331671 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G020082P07AtanH4 : Rat := ((830599226000217754011455 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G020082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082P07AtanP1 : Rat := ((59697220537755955449 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G020082P07AtanP2 : Rat := ((3563758139933471446679771180866872791601 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G020082P07AtanP3 : Rat := ((212746455622831393845235548838510105859979215340137617383849 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G020082P07AtanP4 : Rat := ((12700372079942076253129647086710342863859372595962826931756480155178110776143201 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G020082P07AtanP5 : Rat := ((758176912967860435746910854736253759801342791988239833082669019023036923832804166796870009000252249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G020082P07AtanP6 : Rat := ((45261054380077367594484308469943703313611304449625832267104544426933377637934931079504888083449232156631657443006054801 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G020082P07AtanH6_exact : hsum (-q11EdgeS000G020082P07AtanDown ^ 2) 6 0 = q11EdgeS000G020082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G020082P07AtanDown = N3.frac (7726397643) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7726397643 : Int) * (7726397643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (59697220537755955449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P07AtanDown ^ 2) = (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) := pow_two q11EdgeS000G020082P07AtanDown
  have hBridge8 : (q11EdgeS000G020082P07AtanDown ^ 2) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P07AtanDown ^ 2)) = N3.frac (-59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G020082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G020082P07AtanH5_exact : hsum (-q11EdgeS000G020082P07AtanDown ^ 2) 5 1 = q11EdgeS000G020082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G020082P07AtanDown = N3.frac (7726397643) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7726397643 : Int) * (7726397643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (59697220537755955449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P07AtanDown ^ 2) = (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) := pow_two q11EdgeS000G020082P07AtanDown
  have hBridge8 : (q11EdgeS000G020082P07AtanDown ^ 2) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P07AtanDown ^ 2)) = N3.frac (-59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-59697220537755955449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P07AtanDown ^ 2)) * q11EdgeS000G020082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082P07AtanDown ^ 2)) * q11EdgeS000G020082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082P07AtanDown ^ 2)) * q11EdgeS000G020082P07AtanH6)) = q11EdgeS000G020082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P07AtanDown ^ 2) 5 0 q11EdgeS000G020082P07AtanH6 q11EdgeS000G020082P07AtanH5 q11EdgeS000G020082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7c036373abf0da23 : q11EdgeS000G020082P07AtanH4 = N3.frac (830599226000217754011455) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G020082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P07AtanH4_exact : hsum (-q11EdgeS000G020082P07AtanDown ^ 2) 4 2 = q11EdgeS000G020082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G020082P07AtanDown = N3.frac (7726397643) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7726397643 : Int) * (7726397643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (59697220537755955449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P07AtanDown ^ 2) = (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) := pow_two q11EdgeS000G020082P07AtanDown
  have hBridge8 : (q11EdgeS000G020082P07AtanDown ^ 2) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P07AtanDown ^ 2)) = N3.frac (-59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P07AtanH4 = N3.frac (830599226000217754011455) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7c036373abf0da23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-59697220537755955449 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-59697220537755955449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P07AtanDown ^ 2)) * q11EdgeS000G020082P07AtanH5) = N3.frac (-59697220537755955449) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-59697220537755955449 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830599226000217754011455 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082P07AtanDown ^ 2)) * q11EdgeS000G020082P07AtanH5)) = N3.frac (830599226000217754011455) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830599226000217754011455 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830599226000217754011455 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082P07AtanDown ^ 2)) * q11EdgeS000G020082P07AtanH5)) = q11EdgeS000G020082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P07AtanDown ^ 2) 4 1 q11EdgeS000G020082P07AtanH5 q11EdgeS000G020082P07AtanH4 q11EdgeS000G020082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_98447641aa009758 : q11EdgeS000G020082P07AtanH3 = N3.frac (62760332783927660233478524561497888239495331671) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G020082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P07AtanH3_exact : hsum (-q11EdgeS000G020082P07AtanDown ^ 2) 3 3 = q11EdgeS000G020082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G020082P07AtanDown = N3.frac (7726397643) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7726397643 : Int) * (7726397643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (59697220537755955449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P07AtanDown ^ 2) = (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) := pow_two q11EdgeS000G020082P07AtanDown
  have hBridge8 : (q11EdgeS000G020082P07AtanDown ^ 2) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P07AtanDown ^ 2)) = N3.frac (-59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P07AtanH3 = N3.frac (62760332783927660233478524561497888239495331671) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_98447641aa009758
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P07AtanH4 = N3.frac (830599226000217754011455) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7c036373abf0da23
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-59697220537755955449 : Int) * (830599226000217754011455 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-5509385019224933298008299182842537335074255 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P07AtanDown ^ 2)) * q11EdgeS000G020082P07AtanH4) = N3.frac (-5509385019224933298008299182842537335074255) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-5509385019224933298008299182842537335074255 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62760332783927660233478524561497888239495331671 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082P07AtanDown ^ 2)) * q11EdgeS000G020082P07AtanH4)) = N3.frac (62760332783927660233478524561497888239495331671) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62760332783927660233478524561497888239495331671 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62760332783927660233478524561497888239495331671 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082P07AtanDown ^ 2)) * q11EdgeS000G020082P07AtanH4)) = q11EdgeS000G020082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P07AtanDown ^ 2) 3 2 q11EdgeS000G020082P07AtanH4 q11EdgeS000G020082P07AtanH3 q11EdgeS000G020082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_834559f901d89137 : q11EdgeS000G020082P07AtanH2 = N3.frac (33195921206793462803441955407979302843140163547807173860518079053407717) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G020082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P07AtanH2_exact : hsum (-q11EdgeS000G020082P07AtanDown ^ 2) 2 4 = q11EdgeS000G020082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G020082P07AtanDown = N3.frac (7726397643) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7726397643 : Int) * (7726397643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (59697220537755955449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P07AtanDown ^ 2) = (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) := pow_two q11EdgeS000G020082P07AtanDown
  have hBridge8 : (q11EdgeS000G020082P07AtanDown ^ 2) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P07AtanDown ^ 2)) = N3.frac (-59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P07AtanH2 = N3.frac (33195921206793462803441955407979302843140163547807173860518079053407717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_834559f901d89137
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P07AtanH3 = N3.frac (62760332783927660233478524561497888239495331671) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_98447641aa009758
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-59697220537755955449 : Int) * (62760332783927660233478524561497888239495331671 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-3746617427225084717561435845776429356159676152562287240313754725279 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P07AtanDown ^ 2)) * q11EdgeS000G020082P07AtanH3) = N3.frac (-3746617427225084717561435845776429356159676152562287240313754725279) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-3746617427225084717561435845776429356159676152562287240313754725279 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33195921206793462803441955407979302843140163547807173860518079053407717 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082P07AtanDown ^ 2)) * q11EdgeS000G020082P07AtanH3)) = N3.frac (33195921206793462803441955407979302843140163547807173860518079053407717) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33195921206793462803441955407979302843140163547807173860518079053407717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33195921206793462803441955407979302843140163547807173860518079053407717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082P07AtanDown ^ 2)) * q11EdgeS000G020082P07AtanH3)) = q11EdgeS000G020082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P07AtanDown ^ 2) 2 3 q11EdgeS000G020082P07AtanH3 q11EdgeS000G020082P07AtanH2 q11EdgeS000G020082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_93679c49b17b9ea5 : q11EdgeS000G020082P07AtanH1 = N3.frac (12542196501532726533906301947995691969036532325683229745319804871680764717469303749025673436361) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G020082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P07AtanH1_exact : hsum (-q11EdgeS000G020082P07AtanDown ^ 2) 1 5 = q11EdgeS000G020082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G020082P07AtanDown = N3.frac (7726397643) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7726397643 : Int) * (7726397643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (59697220537755955449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P07AtanDown ^ 2) = (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) := pow_two q11EdgeS000G020082P07AtanDown
  have hBridge8 : (q11EdgeS000G020082P07AtanDown ^ 2) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P07AtanDown ^ 2)) = N3.frac (-59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P07AtanH1 = N3.frac (12542196501532726533906301947995691969036532325683229745319804871680764717469303749025673436361) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_93679c49b17b9ea5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P07AtanH2 = N3.frac (33195921206793462803441955407979302843140163547807173860518079053407717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_834559f901d89137
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-59697220537755955449 : Int) * (33195921206793462803441955407979302843140163547807173860518079053407717 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-1981704229235919169107830868692501013504326432979186199606765447408029690950120354684799933 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P07AtanDown ^ 2)) * q11EdgeS000G020082P07AtanH2) = N3.frac (-1981704229235919169107830868692501013504326432979186199606765447408029690950120354684799933) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-1981704229235919169107830868692501013504326432979186199606765447408029690950120354684799933 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12542196501532726533906301947995691969036532325683229745319804871680764717469303749025673436361 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082P07AtanDown ^ 2)) * q11EdgeS000G020082P07AtanH2)) = N3.frac (12542196501532726533906301947995691969036532325683229745319804871680764717469303749025673436361) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12542196501532726533906301947995691969036532325683229745319804871680764717469303749025673436361 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12542196501532726533906301947995691969036532325683229745319804871680764717469303749025673436361 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082P07AtanDown ^ 2)) * q11EdgeS000G020082P07AtanH2)) = q11EdgeS000G020082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P07AtanDown ^ 2) 1 4 q11EdgeS000G020082P07AtanH2 q11EdgeS000G020082P07AtanH1 q11EdgeS000G020082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_587c2dc018a3178f : q11EdgeS000G020082P07AtanH0 = N3.frac (947861196010548865920062642904052792224459719427698623787105656834598537798004984556385753627613383494235829799197397) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G020082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P07AtanH0_exact : hsum (-q11EdgeS000G020082P07AtanDown ^ 2) 0 6 = q11EdgeS000G020082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G020082P07AtanDown = N3.frac (7726397643) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7726397643 : Int) * (7726397643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (59697220537755955449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P07AtanDown ^ 2) = (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) := pow_two q11EdgeS000G020082P07AtanDown
  have hBridge8 : (q11EdgeS000G020082P07AtanDown ^ 2) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P07AtanDown ^ 2)) = N3.frac (-59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P07AtanH0 = N3.frac (947861196010548865920062642904052792224459719427698623787105656834598537798004984556385753627613383494235829799197397) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_587c2dc018a3178f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P07AtanH1 = N3.frac (12542196501532726533906301947995691969036532325683229745319804871680764717469303749025673436361) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_93679c49b17b9ea5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-59697220537755955449 : Int) * (12542196501532726533906301947995691969036532325683229745319804871680764717469303749025673436361 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-249578090193290125401759505652914960271506767876186660400153205064142328646645780770028130554899112673656217560363 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P07AtanDown ^ 2)) * q11EdgeS000G020082P07AtanH1) = N3.frac (-249578090193290125401759505652914960271506767876186660400153205064142328646645780770028130554899112673656217560363) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-249578090193290125401759505652914960271506767876186660400153205064142328646645780770028130554899112673656217560363 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947861196010548865920062642904052792224459719427698623787105656834598537798004984556385753627613383494235829799197397 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082P07AtanDown ^ 2)) * q11EdgeS000G020082P07AtanH1)) = N3.frac (947861196010548865920062642904052792224459719427698623787105656834598537798004984556385753627613383494235829799197397) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947861196010548865920062642904052792224459719427698623787105656834598537798004984556385753627613383494235829799197397 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947861196010548865920062642904052792224459719427698623787105656834598537798004984556385753627613383494235829799197397 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082P07AtanDown ^ 2)) * q11EdgeS000G020082P07AtanH1)) = q11EdgeS000G020082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P07AtanDown ^ 2) 0 5 q11EdgeS000G020082P07AtanH1 q11EdgeS000G020082P07AtanH0 q11EdgeS000G020082P07AtanH1_exact hBridge33
theorem q11EdgeS000G020082P07AtanP0_exact : (q11EdgeS000G020082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G020082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G020082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4ce384760ceaa46c : q11EdgeS000G020082P07AtanP1 = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G020082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P07AtanP1_exact : (q11EdgeS000G020082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G020082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G020082P07AtanP1 = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4ce384760ceaa46c
  have hBridge2 : q11EdgeS000G020082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082P07AtanDown = N3.frac (7726397643) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7726397643 : Int) * (7726397643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (59697220537755955449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P07AtanDown ^ 2) = (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) := pow_two q11EdgeS000G020082P07AtanDown
  have hBridge10 : (q11EdgeS000G020082P07AtanDown ^ 2) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (59697220537755955449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (59697220537755955449 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P07AtanP0 * (q11EdgeS000G020082P07AtanDown ^ 2)) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59697220537755955449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (59697220537755955449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P07AtanP0 * (q11EdgeS000G020082P07AtanDown ^ 2)) = q11EdgeS000G020082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P07AtanDown ^ 2) 0 q11EdgeS000G020082P07AtanP0 q11EdgeS000G020082P07AtanP1 q11EdgeS000G020082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_53977c3ee5ceebd3 : q11EdgeS000G020082P07AtanP2 = N3.frac (3563758139933471446679771180866872791601) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G020082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P07AtanP2_exact : (q11EdgeS000G020082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G020082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G020082P07AtanP2 = N3.frac (3563758139933471446679771180866872791601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_53977c3ee5ceebd3
  have hBridge2 : q11EdgeS000G020082P07AtanP1 = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4ce384760ceaa46c
  have hBridge3 : q11EdgeS000G020082P07AtanDown = N3.frac (7726397643) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7726397643 : Int) * (7726397643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (59697220537755955449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P07AtanDown ^ 2) = (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) := pow_two q11EdgeS000G020082P07AtanDown
  have hBridge10 : (q11EdgeS000G020082P07AtanDown ^ 2) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59697220537755955449 : Int) * (59697220537755955449 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (3563758139933471446679771180866872791601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P07AtanP1 * (q11EdgeS000G020082P07AtanDown ^ 2)) = N3.frac (3563758139933471446679771180866872791601) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3563758139933471446679771180866872791601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (3563758139933471446679771180866872791601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P07AtanP1 * (q11EdgeS000G020082P07AtanDown ^ 2)) = q11EdgeS000G020082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P07AtanDown ^ 2) 1 q11EdgeS000G020082P07AtanP1 q11EdgeS000G020082P07AtanP2 q11EdgeS000G020082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bea6f54c2817d519 : q11EdgeS000G020082P07AtanP3 = N3.frac (212746455622831393845235548838510105859979215340137617383849) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G020082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P07AtanP3_exact : (q11EdgeS000G020082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G020082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G020082P07AtanP3 = N3.frac (212746455622831393845235548838510105859979215340137617383849) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bea6f54c2817d519
  have hBridge2 : q11EdgeS000G020082P07AtanP2 = N3.frac (3563758139933471446679771180866872791601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_53977c3ee5ceebd3
  have hBridge3 : q11EdgeS000G020082P07AtanDown = N3.frac (7726397643) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7726397643 : Int) * (7726397643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (59697220537755955449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P07AtanDown ^ 2) = (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) := pow_two q11EdgeS000G020082P07AtanDown
  have hBridge10 : (q11EdgeS000G020082P07AtanDown ^ 2) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3563758139933471446679771180866872791601 : Int) * (59697220537755955449 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (212746455622831393845235548838510105859979215340137617383849 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P07AtanP2 * (q11EdgeS000G020082P07AtanDown ^ 2)) = N3.frac (212746455622831393845235548838510105859979215340137617383849) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (212746455622831393845235548838510105859979215340137617383849 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (212746455622831393845235548838510105859979215340137617383849 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P07AtanP2 * (q11EdgeS000G020082P07AtanDown ^ 2)) = q11EdgeS000G020082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P07AtanDown ^ 2) 2 q11EdgeS000G020082P07AtanP2 q11EdgeS000G020082P07AtanP3 q11EdgeS000G020082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_467515935ea64c21 : q11EdgeS000G020082P07AtanP4 = N3.frac (12700372079942076253129647086710342863859372595962826931756480155178110776143201) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G020082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P07AtanP4_exact : (q11EdgeS000G020082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G020082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G020082P07AtanP4 = N3.frac (12700372079942076253129647086710342863859372595962826931756480155178110776143201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_467515935ea64c21
  have hBridge2 : q11EdgeS000G020082P07AtanP3 = N3.frac (212746455622831393845235548838510105859979215340137617383849) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bea6f54c2817d519
  have hBridge3 : q11EdgeS000G020082P07AtanDown = N3.frac (7726397643) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7726397643 : Int) * (7726397643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (59697220537755955449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P07AtanDown ^ 2) = (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) := pow_two q11EdgeS000G020082P07AtanDown
  have hBridge10 : (q11EdgeS000G020082P07AtanDown ^ 2) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (212746455622831393845235548838510105859979215340137617383849 : Int) * (59697220537755955449 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (12700372079942076253129647086710342863859372595962826931756480155178110776143201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P07AtanP3 * (q11EdgeS000G020082P07AtanDown ^ 2)) = N3.frac (12700372079942076253129647086710342863859372595962826931756480155178110776143201) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12700372079942076253129647086710342863859372595962826931756480155178110776143201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (12700372079942076253129647086710342863859372595962826931756480155178110776143201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P07AtanP3 * (q11EdgeS000G020082P07AtanDown ^ 2)) = q11EdgeS000G020082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P07AtanDown ^ 2) 3 q11EdgeS000G020082P07AtanP3 q11EdgeS000G020082P07AtanP4 q11EdgeS000G020082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_141e5d71cc7e08fa : q11EdgeS000G020082P07AtanP5 = N3.frac (758176912967860435746910854736253759801342791988239833082669019023036923832804166796870009000252249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G020082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P07AtanP5_exact : (q11EdgeS000G020082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G020082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G020082P07AtanP5 = N3.frac (758176912967860435746910854736253759801342791988239833082669019023036923832804166796870009000252249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_141e5d71cc7e08fa
  have hBridge2 : q11EdgeS000G020082P07AtanP4 = N3.frac (12700372079942076253129647086710342863859372595962826931756480155178110776143201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_467515935ea64c21
  have hBridge3 : q11EdgeS000G020082P07AtanDown = N3.frac (7726397643) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7726397643 : Int) * (7726397643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (59697220537755955449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P07AtanDown ^ 2) = (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) := pow_two q11EdgeS000G020082P07AtanDown
  have hBridge10 : (q11EdgeS000G020082P07AtanDown ^ 2) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12700372079942076253129647086710342863859372595962826931756480155178110776143201 : Int) * (59697220537755955449 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (758176912967860435746910854736253759801342791988239833082669019023036923832804166796870009000252249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P07AtanP4 * (q11EdgeS000G020082P07AtanDown ^ 2)) = N3.frac (758176912967860435746910854736253759801342791988239833082669019023036923832804166796870009000252249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (758176912967860435746910854736253759801342791988239833082669019023036923832804166796870009000252249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (758176912967860435746910854736253759801342791988239833082669019023036923832804166796870009000252249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P07AtanP4 * (q11EdgeS000G020082P07AtanDown ^ 2)) = q11EdgeS000G020082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P07AtanDown ^ 2) 4 q11EdgeS000G020082P07AtanP4 q11EdgeS000G020082P07AtanP5 q11EdgeS000G020082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3e2ac7cb1649e689 : q11EdgeS000G020082P07AtanP6 = N3.frac (45261054380077367594484308469943703313611304449625832267104544426933377637934931079504888083449232156631657443006054801) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G020082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P07AtanP6_exact : (q11EdgeS000G020082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G020082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G020082P07AtanP6 = N3.frac (45261054380077367594484308469943703313611304449625832267104544426933377637934931079504888083449232156631657443006054801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3e2ac7cb1649e689
  have hBridge2 : q11EdgeS000G020082P07AtanP5 = N3.frac (758176912967860435746910854736253759801342791988239833082669019023036923832804166796870009000252249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_141e5d71cc7e08fa
  have hBridge3 : q11EdgeS000G020082P07AtanDown = N3.frac (7726397643) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7726397643 : Int) * (7726397643 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (59697220537755955449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P07AtanDown ^ 2) = (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanDown) := pow_two q11EdgeS000G020082P07AtanDown
  have hBridge10 : (q11EdgeS000G020082P07AtanDown ^ 2) = N3.frac (59697220537755955449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (758176912967860435746910854736253759801342791988239833082669019023036923832804166796870009000252249 : Int) * (59697220537755955449 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (45261054380077367594484308469943703313611304449625832267104544426933377637934931079504888083449232156631657443006054801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P07AtanP5 * (q11EdgeS000G020082P07AtanDown ^ 2)) = N3.frac (45261054380077367594484308469943703313611304449625832267104544426933377637934931079504888083449232156631657443006054801) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45261054380077367594484308469943703313611304449625832267104544426933377637934931079504888083449232156631657443006054801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (45261054380077367594484308469943703313611304449625832267104544426933377637934931079504888083449232156631657443006054801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P07AtanP5 * (q11EdgeS000G020082P07AtanDown ^ 2)) = q11EdgeS000G020082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P07AtanDown ^ 2) 5 q11EdgeS000G020082P07AtanP5 q11EdgeS000G020082P07AtanP6 q11EdgeS000G020082P07AtanP5_exact hBridge19
def q11EdgeS000G020082P07AtanSeries : QI := ⟨((7193575773755858347356640003548179666502541199585117320796673860998883764464029761335277671084950871897155943085594957699978227861916352444435527389573 : Rat) / (5005 * 2 ^ 494)), ((7193575773988679327792281578718021009982771280416522354983268389906913925914133959944793356603618795599430278335122928297669566540441705297978304212603 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G020082P07AtanShifted : QI := ⟨((7193575773755858347356640003548179666502541199585117320796673860998883764464029761335277671084950871897155943085594957699978227861916352444435527389573 : Rat) / (5005 * 2 ^ 494)), ((7193575773988679327792281578718021009982771280416522354983268389906913925914133959944793356603618795599430278335122928297669566540441705297978304212603 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G020082P07AtanPositive : QI := ⟨((7532379035777101583180206752131793382020269893334949967013712084099312263082149140210875488108899496946119481313808101329632417502337910460743712602711058770115150257 : Rat) / (95462799072265625 * 2 ^ 494)), ((7532379035781542290991859669032151223356941840974034005441828976989152158655296089978231035098406494964413872801771760392898094282596868013544010209219403766436216399 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G020082P07AtanValue : QI := ⟨((1696211371109 : Rat) / 1099511627776), ((1696211371111 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_15a471462f5e7a3f : q11EdgeS000G020082P07AtanSeries.lo = N3.frac (7193575773755858347356640003548179666502541199585117320796673860998883764464029761335277671084950871897155943085594957699978227861916352444435527389573) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07c3396beec7e4fb : q11EdgeS000G020082P07AtanSeries.hi = N3.frac (7193575773988679327792281578718021009982771280416522354983268389906913925914133959944793356603618795599430278335122928297669566540441705297978304212603) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P07AtanSeries_exact : atser q11EdgeS000G020082P07AtanRatio = q11EdgeS000G020082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G020082P07AtanRatio q11EdgeS000G020082P07AtanDown q11EdgeS000G020082P07AtanUp q11EdgeS000G020082P07AtanH0 q11EdgeS000G020082P07AtanP6 q11EdgeS000G020082P07AtanSeries
    q11EdgeS000G020082P07AtanDown_exact q11EdgeS000G020082P07AtanUp_exact q11EdgeS000G020082P07AtanH0_exact q11EdgeS000G020082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P07AtanDown = N3.frac (7726397643) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G020082P07AtanUp = N3.frac (30905590573) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082P07AtanH0 = N3.frac (947861196010548865920062642904052792224459719427698623787105656834598537798004984556385753627613383494235829799197397) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_587c2dc018a3178f
  have hBridge7 : q11EdgeS000G020082P07AtanP6 = N3.frac (45261054380077367594484308469943703313611304449625832267104544426933377637934931079504888083449232156631657443006054801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3e2ac7cb1649e689
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (7726397643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7726397643 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G020082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (7726397643 : Int) * (947861196010548865920062642904052792224459719427698623787105656834598537798004984556385753627613383494235829799197397 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (7323552510747065760781095030546224168990634303134611955743036880758808983293752122778710287427170745945118819446667931472535271 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanH0) = N3.frac (7323552510747065760781095030546224168990634303134611955743036880758808983293752122778710287427170745945118819446667931472535271) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7726397643 : Int) * (45261054380077367594484308469943703313611304449625832267104544426933377637934931079504888083449232156631657443006054801 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (349704903881924599139668140762657965624977672517744442660469898494846834699769358880054012894940934645158644886825388649175234043 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanP6) = N3.frac (349704903881924599139668140762657965624977672517744442660469898494846834699769358880054012894940934645158644886825388649175234043) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (349704903881924599139668140762657965624977672517744442660469898494846834699769358880054012894940934645158644886825388649175234043 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (349704903881924599139668140762657965624977672517744442660469898494846834699769358880054012894940934645158644886825388649175234043 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanP6) / (13 : Rat)) = N3.frac (349704903881924599139668140762657965624977672517744442660469898494846834699769358880054012894940934645158644886825388649175234043) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((7323552510747065760781095030546224168990634303134611955743036880758808983293752122778710287427170745945118819446667931472535271 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (349704903881924599139668140762657965624977672517744442660469898494846834699769358880054012894940934645158644886825388649175234043 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7193575773755858347356640003548179666502541199585117320796673860998883764464029761335277671084950871897155943085594957699978227861916352444435527389573 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanH0) - ((q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanP6) / (13 : Rat))) = N3.frac (7193575773755858347356640003548179666502541199585117320796673860998883764464029761335277671084950871897155943085594957699978227861916352444435527389573) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((7323552510747065760781095030546224168990634303134611955743036880758808983293752122778710287427170745945118819446667931472535271 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (349704903881924599139668140762657965624977672517744442660469898494846834699769358880054012894940934645158644886825388649175234043 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7193575773755858347625912779537261607840085667972363954327906668837546985312591583176309733803773278234797533014699477376750384424771901704300457602683 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanH0) + ((q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanP6) / (13 : Rat))) = N3.frac (7193575773755858347625912779537261607840085667972363954327906668837546985312591583176309733803773278234797533014699477376750384424771901704300457602683) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30905590573 : Int) * 274877906944 - (7726397643 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G020082P07AtanUp - q11EdgeS000G020082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((7193575773755858347625912779537261607840085667972363954327906668837546985312591583176309733803773278234797533014699477376750384424771901704300457602683 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7193575773988679327792281578718021009982771280416522354983268389906913925914133959944793356603618795599430278335122928297669566540441705297978304212603 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanH0) + ((q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G020082P07AtanUp - q11EdgeS000G020082P07AtanDown)) = N3.frac (7193575773988679327792281578718021009982771280416522354983268389906913925914133959944793356603618795599430278335122928297669566540441705297978304212603) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G020082P07AtanSeries.lo = N3.frac (7193575773755858347356640003548179666502541199585117320796673860998883764464029761335277671084950871897155943085594957699978227861916352444435527389573) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_15a471462f5e7a3f
  have hBridge52 : q11EdgeS000G020082P07AtanSeries.hi = N3.frac (7193575773988679327792281578718021009982771280416522354983268389906913925914133959944793356603618795599430278335122928297669566540441705297978304212603) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_07c3396beec7e4fb
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (7193575773755858347356640003548179666502541199585117320796673860998883764464029761335277671084950871897155943085594957699978227861916352444435527389573 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (7193575773755858347356640003548179666502541199585117320796673860998883764464029761335277671084950871897155943085594957699978227861916352444435527389573 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanH0) - ((q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanP6) / (13 : Rat))) = q11EdgeS000G020082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (7193575773988679327792281578718021009982771280416522354983268389906913925914133959944793356603618795599430278335122928297669566540441705297978304212603 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (7193575773988679327792281578718021009982771280416522354983268389906913925914133959944793356603618795599430278335122928297669566540441705297978304212603 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanH0) + ((q11EdgeS000G020082P07AtanDown * q11EdgeS000G020082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G020082P07AtanUp - q11EdgeS000G020082P07AtanDown)) = q11EdgeS000G020082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2a0c09c6751766f2 : q11EdgeS000G020082P07AtanShifted.lo = N3.frac (7193575773755858347356640003548179666502541199585117320796673860998883764464029761335277671084950871897155943085594957699978227861916352444435527389573) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02595cb64b83fe1a : q11EdgeS000G020082P07AtanShifted.hi = N3.frac (7193575773988679327792281578718021009982771280416522354983268389906913925914133959944793356603618795599430278335122928297669566540441705297978304212603) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P07AtanShifted_exact : atanS q11EdgeS000G020082P07AtanReduced = q11EdgeS000G020082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G020082P07AtanReduced q11EdgeS000G020082P07AtanRatio q11EdgeS000G020082P07AtanIndex q11EdgeS000G020082P07AtanSeries q11EdgeS000G020082P07AtanShifted
    q11EdgeS000G020082P07AtanIndex_exact q11EdgeS000G020082P07AtanRatio_exact q11EdgeS000G020082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P07AtanSeries.lo = N3.frac (7193575773755858347356640003548179666502541199585117320796673860998883764464029761335277671084950871897155943085594957699978227861916352444435527389573) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_15a471462f5e7a3f
  have hBridge5 : q11EdgeS000G020082P07AtanSeries.hi = N3.frac (7193575773988679327792281578718021009982771280416522354983268389906913925914133959944793356603618795599430278335122928297669566540441705297978304212603) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_07c3396beec7e4fb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (7193575773755858347356640003548179666502541199585117320796673860998883764464029761335277671084950871897155943085594957699978227861916352444435527389573 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7193575773755858347356640003548179666502541199585117320796673860998883764464029761335277671084950871897155943085594957699978227861916352444435527389573 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G020082P07AtanSeries.lo) = N3.frac (7193575773755858347356640003548179666502541199585117320796673860998883764464029761335277671084950871897155943085594957699978227861916352444435527389573) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (7193575773988679327792281578718021009982771280416522354983268389906913925914133959944793356603618795599430278335122928297669566540441705297978304212603 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7193575773988679327792281578718021009982771280416522354983268389906913925914133959944793356603618795599430278335122928297669566540441705297978304212603 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G020082P07AtanSeries.hi) = N3.frac (7193575773988679327792281578718021009982771280416522354983268389906913925914133959944793356603618795599430278335122928297669566540441705297978304212603) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G020082P07AtanShifted.lo = N3.frac (7193575773755858347356640003548179666502541199585117320796673860998883764464029761335277671084950871897155943085594957699978227861916352444435527389573) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2a0c09c6751766f2
  have hBridge17 : q11EdgeS000G020082P07AtanShifted.hi = N3.frac (7193575773988679327792281578718021009982771280416522354983268389906913925914133959944793356603618795599430278335122928297669566540441705297978304212603) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_02595cb64b83fe1a
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (7193575773755858347356640003548179666502541199585117320796673860998883764464029761335277671084950871897155943085594957699978227861916352444435527389573 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (7193575773755858347356640003548179666502541199585117320796673860998883764464029761335277671084950871897155943085594957699978227861916352444435527389573 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G020082P07AtanSeries.lo) = q11EdgeS000G020082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (7193575773988679327792281578718021009982771280416522354983268389906913925914133959944793356603618795599430278335122928297669566540441705297978304212603 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (7193575773988679327792281578718021009982771280416522354983268389906913925914133959944793356603618795599430278335122928297669566540441705297978304212603 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G020082P07AtanSeries.hi) = q11EdgeS000G020082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G020082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c1dc49b8c91b3057 : q11EdgeS000G020082P07AtanPositive.lo = N3.frac (7532379035777101583180206752131793382020269893334949967013712084099312263082149140210875488108899496946119481313808101329632417502337910460743712602711058770115150257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1889b7dd88b9c5b7 : q11EdgeS000G020082P07AtanPositive.hi = N3.frac (7532379035781542290991859669032151223356941840974034005441828976989152158655296089978231035098406494964413872801771760392898094282596868013544010209219403766436216399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P07AtanPositive_exact : atanP q11EdgeS000G020082P07AtanMagnitude = q11EdgeS000G020082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G020082P07AtanMagnitude q11EdgeS000G020082P07AtanReduced q11EdgeS000G020082P07AtanShifted q11EdgeS000G020082P07AtanPositive
    q11EdgeS000G020082P07AtanReduced_exact q11EdgeS000G020082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P07AtanMagnitude = N3.frac (800677931378072491603) (22505832318750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22505832318750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22505832318749999999 rfl
  have hInt7 : (1 : Int) * 22505832318750000000 < (800677931378072491603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778172099059322491602 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G020082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G020082P07AtanShifted.lo = N3.frac (7193575773755858347356640003548179666502541199585117320796673860998883764464029761335277671084950871897155943085594957699978227861916352444435527389573) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2a0c09c6751766f2
  have hBridge24 : q11EdgeS000G020082P07AtanShifted.hi = N3.frac (7193575773988679327792281578718021009982771280416522354983268389906913925914133959944793356603618795599430278335122928297669566540441705297978304212603) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_02595cb64b83fe1a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (7193575773988679327792281578718021009982771280416522354983268389906913925914133959944793356603618795599430278335122928297669566540441705297978304212603 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7532379035777101583180206752131793382020269893334949967013712084099312263082149140210875488108899496946119481313808101329632417502337910460743712602711058770115150257 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082P07AtanShifted.hi) = N3.frac (7532379035777101583180206752131793382020269893334949967013712084099312263082149140210875488108899496946119481313808101329632417502337910460743712602711058770115150257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (7193575773755858347356640003548179666502541199585117320796673860998883764464029761335277671084950871897155943085594957699978227861916352444435527389573 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7532379035781542290991859669032151223356941840974034005441828976989152158655296089978231035098406494964413872801771760392898094282596868013544010209219403766436216399 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082P07AtanShifted.lo) = N3.frac (7532379035781542290991859669032151223356941840974034005441828976989152158655296089978231035098406494964413872801771760392898094282596868013544010209219403766436216399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G020082P07AtanPositive.lo = N3.frac (7532379035777101583180206752131793382020269893334949967013712084099312263082149140210875488108899496946119481313808101329632417502337910460743712602711058770115150257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1dc49b8c91b3057
  have hBridge46 : q11EdgeS000G020082P07AtanPositive.hi = N3.frac (7532379035781542290991859669032151223356941840974034005441828976989152158655296089978231035098406494964413872801771760392898094282596868013544010209219403766436216399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1889b7dd88b9c5b7
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7532379035777101583180206752131793382020269893334949967013712084099312263082149140210875488108899496946119481313808101329632417502337910460743712602711058770115150257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7532379035777101583180206752131793382020269893334949967013712084099312263082149140210875488108899496946119481313808101329632417502337910460743712602711058770115150257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082P07AtanShifted.hi) = q11EdgeS000G020082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7532379035781542290991859669032151223356941840974034005441828976989152158655296089978231035098406494964413872801771760392898094282596868013544010209219403766436216399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7532379035781542290991859669032151223356941840974034005441828976989152158655296089978231035098406494964413872801771760392898094282596868013544010209219403766436216399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082P07AtanShifted.lo) = q11EdgeS000G020082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G020082P07AtanValue_exact : atanI q11EdgeS000G020082P07AtanArgument = q11EdgeS000G020082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G020082P07AtanArgument q11EdgeS000G020082P07AtanMagnitude q11EdgeS000G020082P07AtanPositive q11EdgeS000G020082P07AtanValue
    q11EdgeS000G020082P07AtanMagnitude_exact q11EdgeS000G020082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P07AtanArgument = N3.frac (800677931378072491603) (22505832318750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22505832318750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22505832318749999999 rfl
  have hInt7 : (0 : Int) * 22505832318750000000 ≤ (800677931378072491603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800677931378072491603 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G020082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082P07AtanPositive.lo = N3.frac (7532379035777101583180206752131793382020269893334949967013712084099312263082149140210875488108899496946119481313808101329632417502337910460743712602711058770115150257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1dc49b8c91b3057
  have hBridge10 : q11EdgeS000G020082P07AtanPositive.hi = N3.frac (7532379035781542290991859669032151223356941840974034005441828976989152158655296089978231035098406494964413872801771760392898094282596868013544010209219403766436216399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1889b7dd88b9c5b7
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1696211371109 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7532379035777101583180206752131793382020269893334949967013712084099312263082149140210875488108899496946119481313808101329632417502337910460743712602711058770115150257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 268177424192998230028320303082639677828749341881188450508821287038748808192412793180105239050454771552748694234896336537006746385761509126702273325709442032894738432 rfl
  have hInt13 : (7532379035777101583180206752131793382020269893334949967013712084099312263082149140210875488108899496946119481313808101329632417502337910460743712602711058770115150257 : Int) * 1099511627776 < ((1696211371109 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4614432417785608369366959114140734497256167440630742990131828895125309177055376872039311025272288139589418115222178709585404853075125324610167205074290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G020082P07AtanPositive.lo) = N3.frac (1696211371109) 1099511627776 := root129_rdn_cert (1696211371109 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1696211371111 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7532379035781542290991859669032151223356941840974034005441828976989152158655296089978231035098406494964413872801771760392898094282596868013544010209219403766436216399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 268177456682489112883951410828978293909363809127798277579475338531350036499025105336384757565784472512903372962160933427408228609219363779059933558469607343075098623 rfl
  have hInt17 : (7532379035781542290991859669032151223356941840974034005441828976989152158655296089978231035098406494964413872801771760392898094282596868013544010209219403766436216399 : Int) * 1099511627776 ≤ (1696211371111 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4614432385296117486511328006394395881175552973384133163061174843632707948748764559883031506756958438629263436494914112695003370851667469957809544841530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G020082P07AtanPositive.hi) = N3.frac (1696211371111) 1099511627776 := root129_rup_cert (1696211371111 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G020082P07AtanValue.lo = N3.frac (1696211371109) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G020082P07AtanValue.hi = N3.frac (1696211371111) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696211371109 : Int) * 1099511627776 = (1696211371109 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G020082P07AtanPositive.lo) = q11EdgeS000G020082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696211371111 : Int) * 1099511627776 = (1696211371111 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G020082P07AtanPositive.hi) = q11EdgeS000G020082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G020082P07 : EV := ⟨⟨((-998121074461 : Rat) / 1099511627776), ((-499060537229 : Rat) / 549755813888)⟩, ⟨((545038442685 : Rat) / 2199023255552), ((8516225667 : Rat) / 34359738368)⟩, ⟨((1696211371109 : Rat) / 1099511627776), ((1696211371111 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G020082P07AtU_exact : edge q11EdgeS000G020082P07U q11EdgeS000G020082Y = q11EdgeS000G020082P07 := by
  refine q11Edge082_exact q11EdgeS000G020082P07U q11EdgeS000G020082Y q11EdgeS000G020082P07LogArgument q11EdgeS000G020082P07AtanArgument q11EdgeS000G020082P07LogValue q11EdgeS000G020082P07AtanValue q11EdgeS000G020082P07
    q11EdgeS000G020082P07LogArgument_exact q11EdgeS000G020082P07AtanArgument_exact q11EdgeS000G020082P07LogValue_exact q11EdgeS000G020082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P07U = N3.frac (800677931378072491603) (625154539383569250625) := rfl
  have hBridge5 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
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
  have hInt17 : 0 < (625154539383569250625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625154539383569250624 rfl
  have hInt18 : (0 : Int) * 625154539383569250625 ≤ (800677931378072491603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800677931378072491603 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G020082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000247263013710801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000247263013710800 rfl
  have hInt22 : (0 : Int) * 1000247263013710801 ≤ (36009331710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36009331710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G020082P07LogValue.lo = N3.frac (545038442685) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G020082P07LogValue.hi = N3.frac (8516225667) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (545038442685 : Int) * (2199023255552 : Int) = (545038442685 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P07LogValue.lo) = N3.frac (545038442685) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (8516225667 : Int) * (34359738368 : Int) = (8516225667 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P07LogValue.hi) = N3.frac (8516225667) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G020082P07AtanValue.lo = N3.frac (1696211371109) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G020082P07AtanValue.hi = N3.frac (1696211371111) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((545038442685 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1653984812867 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1653984812867) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625154539383569250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374729370418367452767028510720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (800677931378072491603 : Int) * (-1653984812867 : Int) * (1374729370418367452767028510720000 : Int) = (-1324309138497097897451148383855801 : Int) * 625154539383569250625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1324309138497097897451148383855801) (1374729370418367452767028510720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36009331710000000 : Int) * (1696211371109 : Int) * (8592058565114796579793928192 : Int) = (477183108691702277862421875 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G020082Y * q11EdgeS000G020082P07AtanValue.lo) = N3.frac (477183108691702277862421875) (8592058565114796579793928192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374729370418367452767028510720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374729370418367452767028510720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1324309138497097897451148383855801 : Int) * 8592058565114796579793928192 + (477183108691702277862421875 : Int) * 1374729370418367452767028510720000) * (1374729370418367452767028510720000 : Int) = (-1247959841106425532993160883855801 : Int) * 1374729370418367452767028510720000 * 8592058565114796579793928192 := rfl
  have hBridge57 : ((q11EdgeS000G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P07AtanValue.lo)) = N3.frac (-1247959841106425532993160883855801) (1374729370418367452767028510720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((8516225667 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-25843512701 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P07LogValue.hi) - (1 : Rat)) = N3.frac (-25843512701) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625154539383569250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21480146412786991449484820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (800677931378072491603 : Int) * (-25843512701 : Int) * (21480146412786991449484820480000 : Int) = (-20692330288979622869640846349703 : Int) * 625154539383569250625 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS000G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P07LogValue.hi) - (1 : Rat))) = N3.frac (-20692330288979622869640846349703) (21480146412786991449484820480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36009331710000000 : Int) * (1696211371111 : Int) * (8592058565114796579793928192 : Int) = (477183108692264923670390625 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G020082Y * q11EdgeS000G020082P07AtanValue.hi) = N3.frac (477183108692264923670390625) (8592058565114796579793928192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21480146412786991449484820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21480146412786991449484820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-20692330288979622869640846349703 : Int) * 8592058565114796579793928192 + (477183108692264923670390625 : Int) * 21480146412786991449484820480000) * (21480146412786991449484820480000 : Int) = (-19499372517248960560464869787203 : Int) * 21480146412786991449484820480000 * 8592058565114796579793928192 := rfl
  have hBridge77 : ((q11EdgeS000G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P07AtanValue.hi)) = N3.frac (-19499372517248960560464869787203) (21480146412786991449484820480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374729370418367452767028510720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-998121074461 : Int) * 1374729370418367452767028510720000 ≤ (-1247959841106425532993160883855801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1070736411099447750324419951591424 rfl
  have hInt80 : (-1247959841106425532993160883855801 : Int) * 1099511627776 < ((-998121074461 : Int)+1) * 1374729370418367452767028510720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303992959318919702442608559128575 rfl
  have hBridge81 : (rdn ((q11EdgeS000G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P07AtanValue.lo))) = N3.frac (-998121074461) 1099511627776 := root129_rdn_cert (-998121074461 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21480146412786991449484820480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-998121074458 : Int)-1) * 21480146412786991449484820480000 < (-19499372517248960560464869787203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16583178977080588516874856169471 rfl
  have hInt84 : (-19499372517248960560464869787203 : Int) * 1099511627776 ≤ (-998121074458 : Int) * 21480146412786991449484820480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4896967435706402932609964310528 rfl
  have hBridge85 : (rup ((q11EdgeS000G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P07AtanValue.hi))) = N3.frac (-998121074458) 1099511627776 := root129_rup_cert (-998121074458 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G020082P07.g.lo = N3.frac (-998121074461) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-998121074461 : Int) * 1099511627776 = (-998121074461 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P07AtanValue.lo))) = q11EdgeS000G020082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G020082P07.g.hi = N3.frac (-499060537229) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-998121074458 : Int) * 549755813888 = (-499060537229 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P07AtanValue.hi))) = q11EdgeS000G020082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G020082P07.l.lo = N3.frac (545038442685) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (545038442685 : Int) * 2199023255552 = (545038442685 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P07LogValue.lo) = q11EdgeS000G020082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G020082P07.l.hi = N3.frac (8516225667) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (8516225667 : Int) * 34359738368 = (8516225667 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P07LogValue.hi) = q11EdgeS000G020082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G020082P07.a.lo = N3.frac (1696211371109) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1696211371109 : Int) * 1099511627776 = (1696211371109 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G020082P07AtanValue.lo = q11EdgeS000G020082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G020082P07.a.hi = N3.frac (1696211371111) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1696211371111 : Int) * 1099511627776 = (1696211371111 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G020082P07AtanValue.hi = q11EdgeS000G020082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G020082P07_exact : edge (q11EdgeS000G020082X - pinnedEdge 7) q11EdgeS000G020082Y = q11EdgeS000G020082P07 := by
  rw [q11EdgeS000G020082P07U_exact]
  exact q11EdgeS000G020082P07AtU_exact

end Li2Lean.P0.Q11Data
end
