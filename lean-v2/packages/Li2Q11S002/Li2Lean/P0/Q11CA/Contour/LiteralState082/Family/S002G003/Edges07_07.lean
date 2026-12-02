/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G003.Coordinates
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
def q11EdgeS002G003082P07U : Rat := ((199399267283044743403 : Rat) / 156892630737888375625)
def q11EdgeS002G003082P07LogArgument : Rat := ((40286633394977685089240413595070112020409 : Rat) / 24615297579855396340947542382501094140625)
def q11EdgeS002G003082P07AtanArgument : Rat := ((199399267283044743403 : Rat) / 22947017278125000000)
theorem q11EdgeS002G003082P07U_exact : q11EdgeS002G003082X - pinnedEdge 7 = q11EdgeS002G003082P07U := by
  have hBridge1 : q11EdgeS002G003082X = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156892630737888375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007227814905353327849 : Int) * 32 - (36 : Int) * 1255141045903107005000) * (156892630737888375625 : Int) = (199399267283044743403 : Int) * 1255141045903107005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G003082X - pinnedEdge 7) = N3.frac (199399267283044743403) (156892630737888375625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G003082P07U = N3.frac (199399267283044743403) (156892630737888375625) := rfl
  have hInt9 : (156892630737888375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156892630737888375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (199399267283044743403 : Int) * 156892630737888375625 = (199399267283044743403 : Int) * 156892630737888375625 := rfl
  have hBridge12 : (q11EdgeS002G003082X - pinnedEdge 7) = q11EdgeS002G003082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G003082P07LogArgument_exact : q11EdgeS002G003082P07U ^ 2 + q11EdgeS002G003082Y ^ 2 = q11EdgeS002G003082P07LogArgument := by
  have hBridge1 : q11EdgeS002G003082P07U = N3.frac (199399267283044743403) (156892630737888375625) := rfl
  have hInt2 : (156892630737888375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156892630737888375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24615297579855396340947542382501094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (199399267283044743403 : Int) * (199399267283044743403 : Int) * (24615297579855396340947542382501094140625 : Int) = (39760067793015117805636897970070112020409 : Int) * 156892630737888375625 * 156892630737888375625 := rfl
  have hBridge6 : (q11EdgeS002G003082P07U * q11EdgeS002G003082P07U) = N3.frac (39760067793015117805636897970070112020409) (24615297579855396340947542382501094140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P07U ^ 2) = (q11EdgeS002G003082P07U * q11EdgeS002G003082P07U) := pow_two q11EdgeS002G003082P07U
  have hBridge8 : (q11EdgeS002G003082P07U ^ 2) = N3.frac (39760067793015117805636897970070112020409) (24615297579855396340947542382501094140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt10 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36715227645000000 : Int) * (36715227645000000 : Int) * (63015161804429814632825708499202801 : Int) = (1348007941024172246025000000000000 : Int) * 251028209180621401 * 251028209180621401 := rfl
  have hBridge14 : (q11EdgeS002G003082Y * q11EdgeS002G003082Y) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G003082Y ^ 2) = (q11EdgeS002G003082Y * q11EdgeS002G003082Y) := pow_two q11EdgeS002G003082Y
  have hBridge16 : (q11EdgeS002G003082Y ^ 2) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := hBridge15.trans hBridge14
  have hInt17 : (24615297579855396340947542382501094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24615297579855396340947542382501094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39760067793015117805636897970070112020409 : Int) * 63015161804429814632825708499202801 + (1348007941024172246025000000000000 : Int) * 24615297579855396340947542382501094140625) * (24615297579855396340947542382501094140625 : Int) = (40286633394977685089240413595070112020409 : Int) * 24615297579855396340947542382501094140625 * 63015161804429814632825708499202801 := rfl
  have hBridge21 : ((q11EdgeS002G003082P07U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = N3.frac (40286633394977685089240413595070112020409) (24615297579855396340947542382501094140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G003082P07LogArgument = N3.frac (40286633394977685089240413595070112020409) (24615297579855396340947542382501094140625) := rfl
  have hInt23 : (24615297579855396340947542382501094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24615297579855396340947542382501094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40286633394977685089240413595070112020409 : Int) * 24615297579855396340947542382501094140625 = (40286633394977685089240413595070112020409 : Int) * 24615297579855396340947542382501094140625 := rfl
  have hBridge26 : ((q11EdgeS002G003082P07U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = q11EdgeS002G003082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G003082P07AtanArgument_exact : q11EdgeS002G003082P07U / q11EdgeS002G003082Y = q11EdgeS002G003082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G003082P07U = N3.frac (199399267283044743403) (156892630737888375625) := rfl
  have hBridge2 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt3 : (156892630737888375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22947017278125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36715227645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (199399267283044743403 : Int) * 251028209180621401 * (22947017278125000000 : Int) = (199399267283044743403 : Int) * 156892630737888375625 * (36715227645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G003082P07U / q11EdgeS002G003082Y) = N3.frac (199399267283044743403) (22947017278125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G003082P07AtanArgument = N3.frac (199399267283044743403) (22947017278125000000) := rfl
  have hInt10 : (22947017278125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22947017278125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199399267283044743403 : Int) * 22947017278125000000 = (199399267283044743403 : Int) * 22947017278125000000 := rfl
  have hBridge13 : (q11EdgeS002G003082P07U / q11EdgeS002G003082Y) = q11EdgeS002G003082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G003082P07LogK : Int := 1
def q11EdgeS002G003082P07LogDown : Rat := ((899758000447 : Rat) / 1099511627776)
def q11EdgeS002G003082P07LogUp : Rat := ((14058718757 : Rat) / 17179869184)
def q11EdgeS002G003082P07LogY : Rat := ((-199753627329 : Rat) / 1999269628223)
theorem q11EdgeS002G003082P07LogK_exact : logRed q11EdgeS002G003082P07LogArgument = q11EdgeS002G003082P07LogK := by
  have hBridge1 : q11EdgeS002G003082P07LogArgument = N3.frac (40286633394977685089240413595070112020409) (24615297579855396340947542382501094140625) := rfl
  have hInt2 : (24615297579855396340947542382501094140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8934518086257427398497461243930000983614 : Int) * 40286633394977685089240413595070112020409 + (-14622681425408349073657370086707715297597 : Int) * 24615297579855396340947542382501094140625 = 1 := rfl
  have hBridge4 : q11EdgeS002G003082P07LogArgument.num = (40286633394977685089240413595070112020409 : Int) ∧ q11EdgeS002G003082P07LogArgument.den = (24615297579855396340947542382501094140625 : Nat) := N3.canonical hInt2 (8934518086257427398497461243930000983614) (-14622681425408349073657370086707715297597) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40286633394977685089240413595070112020409 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40286633394977685089240413595070112020409 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40286633394977685089240413595070112020409 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24615297579855396340947542382501094140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24615297579855396340947542382501094140625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24615297579855396340947542382501094140625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24615297579855396340947542382501094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24615297579855396340947542382501094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40286633394977685089240413595070112020409 : Int) * 1 * (24615297579855396340947542382501094140625 : Int) = (40286633394977685089240413595070112020409 : Int) * 24615297579855396340947542382501094140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G003082P07LogArgument / pow2z (0 : Int)) = N3.frac (40286633394977685089240413595070112020409) (24615297579855396340947542382501094140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24615297579855396340947542382501094140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24615297579855396340947542382501094140624 rfl
  have hInt41 : (4 : Int) * 24615297579855396340947542382501094140625 < (40286633394977685089240413595070112020409 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22398709865511469903931071255205959498726 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G003082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G003082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G003082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40286633394977685089240413595070112020409 : Int) - (Nat.log2 24615297579855396340947542382501094140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G003082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G003082P07LogDown_exact : rdn (q11EdgeS002G003082P07LogArgument / pow2z q11EdgeS002G003082P07LogK) = q11EdgeS002G003082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G003082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G003082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P07LogArgument = N3.frac (40286633394977685089240413595070112020409) (24615297579855396340947542382501094140625) := rfl
  have hInt10 : (24615297579855396340947542382501094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49230595159710792681895084765002188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40286633394977685089240413595070112020409 : Int) * 1 * (49230595159710792681895084765002188281250 : Int) = (40286633394977685089240413595070112020409 : Int) * 24615297579855396340947542382501094140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P07LogArgument / pow2z q11EdgeS002G003082P07LogK) = N3.frac (40286633394977685089240413595070112020409) (49230595159710792681895084765002188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49230595159710792681895084765002188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (899758000447 : Int) * 49230595159710792681895084765002188281250 ≤ (40286633394977685089240413595070112020409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9736237399768968523077182889648061561634 rfl
  have hInt18 : (40286633394977685089240413595070112020409 : Int) * 1099511627776 < ((899758000447 : Int)+1) * 49230595159710792681895084765002188281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39494357759941824158817901875354126719615 rfl
  have hBridge19 : (rdn (q11EdgeS002G003082P07LogArgument / pow2z q11EdgeS002G003082P07LogK)) = N3.frac (899758000447) 1099511627776 := root129_rdn_cert (899758000447 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082P07LogDown = N3.frac (899758000447) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899758000447 : Int) * 1099511627776 = (899758000447 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G003082P07LogArgument / pow2z q11EdgeS002G003082P07LogK)) = q11EdgeS002G003082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082P07LogUp_exact : rup (q11EdgeS002G003082P07LogArgument / pow2z q11EdgeS002G003082P07LogK) = q11EdgeS002G003082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G003082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G003082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P07LogArgument = N3.frac (40286633394977685089240413595070112020409) (24615297579855396340947542382501094140625) := rfl
  have hInt10 : (24615297579855396340947542382501094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49230595159710792681895084765002188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40286633394977685089240413595070112020409 : Int) * 1 * (49230595159710792681895084765002188281250 : Int) = (40286633394977685089240413595070112020409 : Int) * 24615297579855396340947542382501094140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P07LogArgument / pow2z q11EdgeS002G003082P07LogK) = N3.frac (40286633394977685089240413595070112020409) (49230595159710792681895084765002188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49230595159710792681895084765002188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((899758000448 : Int)-1) * 49230595159710792681895084765002188281250 < (40286633394977685089240413595070112020409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9736237399768968523077182889648061561633 rfl
  have hInt18 : (40286633394977685089240413595070112020409 : Int) * 1099511627776 ≤ (899758000448 : Int) * 49230595159710792681895084765002188281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39494357759941824158817901875354126719616 rfl
  have hBridge19 : (rup (q11EdgeS002G003082P07LogArgument / pow2z q11EdgeS002G003082P07LogK)) = N3.frac (899758000448) 1099511627776 := root129_rup_cert (899758000448 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082P07LogUp = N3.frac (14058718757) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899758000448 : Int) * 17179869184 = (14058718757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G003082P07LogArgument / pow2z q11EdgeS002G003082P07LogK)) = q11EdgeS002G003082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082P07LogY_exact : logCoordinate q11EdgeS002G003082P07LogDown = q11EdgeS002G003082P07LogY := by
  have hBridge1 : q11EdgeS002G003082P07LogDown = N3.frac (899758000447) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((899758000447 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-199753627329 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G003082P07LogDown - (1 : Rat)) = N3.frac (-199753627329) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((899758000447 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1999269628223 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G003082P07LogDown + (1 : Rat)) = N3.frac (1999269628223) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-199753627329 : Int) * 1099511627776 * (1999269628223 : Int) = (-199753627329 : Int) * 1099511627776 * (1999269628223 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G003082P07LogDown - (1 : Rat)) / (q11EdgeS002G003082P07LogDown + (1 : Rat))) = N3.frac (-199753627329) (1999269628223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G003082P07LogDown = ((q11EdgeS002G003082P07LogDown - (1 : Rat)) / (q11EdgeS002G003082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G003082P07LogDown = N3.frac (-199753627329) (1999269628223) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G003082P07LogY = N3.frac (-199753627329) (1999269628223) := rfl
  have hInt23 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-199753627329 : Int) * 1999269628223 = (-199753627329 : Int) * 1999269628223 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G003082P07LogDown = q11EdgeS002G003082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G003082P07LogH0 : Rat := ((56302516094849630535312496570442394404769805294912100870382237282405074207997533649693762814717726584743185786505107787878804 : Rat) / 56114664968105242534509968125655992175990043539020911696359036830577067337278156571711040331586963558991744416482163186880695)
def q11EdgeS002G003082P07LogH1 : Rat := ((14123609788106834075156088415330295111746542518677214546907851207405204609512001295069961442831105047 : Rat) / 42116753997816597614828217406807764086979682782412189989605972622342888864099523540930438817318899365)
def q11EdgeS002G003082P07LogH2 : Rat := ((707506937060828019377170503973871919694515980933870270108265420858695839904 : Rat) / 3512294312053947107527472862807393127648215145673031000746515457272766931895)
def q11EdgeS002G003082P07LogH3 : Rat := ((25302673726801446377974887848465770107485353639505 : Rat) / 175743049929147520331113953647372636104788906051851)
def q11EdgeS002G003082P07LogH4 : Rat := ((44326983114364096160583188 : Rat) / 395710825587158331175635171)
def q11EdgeS002G003082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082P07LogP1 : Rat := ((39901511631093015674241 : Rat) / 3997079046334932638137729)
def q11EdgeS002G003082P07LogP2 : Rat := ((1592130630446251212176193789109796507830926081 : Rat) / 15976640902649774575555813967942966918617173277441)
def q11EdgeS002G003082P07LogP3 : Rat := ((63528418868970548567066951756685938707442003887876948936855646779521 : Rat) / 63859896582799038318681324778316238684513002648600563649936644677686671489)
def q11EdgeS002G003082P07LogP4 : Rat := ((2534879944405177347359834321283657234274586986358626015936773692312488430228436286086018561 : Rat) / 255253054532221803726231620647319782345331410802498121149127106802078114327875900248063265559508481)
def q11EdgeS002G003082P07LogP5 : Rat := ((101145541585107600869444992479588694834260976478170342315148318712720295001529559646005922765024783974374655587201 : Rat) / 1020266635783731682445635784102836221381637155254925667206527942374128497041421028576564369665217519254395353026948421579649)
def q11EdgeS002G003082P07LogP6 : Rat := ((4035860003991373233225674967318421180816324087113501309961214162614197092426264122428225264020289163945440877158771666490616658784989441 : Rat) / 4078086391565788291516727580150779235302675412262515439781801512844622659814503714827457332797878947397445323621099381612434975441510545839805477121)
theorem q11EdgeS002G003082P07LogH6_exact : hsum (q11EdgeS002G003082P07LogY ^ 2) 6 0 = q11EdgeS002G003082P07LogH6 := by
  have hBridge1 : q11EdgeS002G003082P07LogY = N3.frac (-199753627329) (1999269628223) := rfl
  have hInt2 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199753627329 : Int) * (-199753627329 : Int) * (3997079046334932638137729 : Int) = (39901511631093015674241 : Int) * 1999269628223 * 1999269628223 := rfl
  have hBridge6 : (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) = N3.frac (39901511631093015674241) (3997079046334932638137729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P07LogY ^ 2) = (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) := pow_two q11EdgeS002G003082P07LogY
  have hBridge8 : (q11EdgeS002G003082P07LogY ^ 2) = N3.frac (39901511631093015674241) (3997079046334932638137729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G003082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G003082P07LogH5_exact : hsum (q11EdgeS002G003082P07LogY ^ 2) 5 1 = q11EdgeS002G003082P07LogH5 := by
  have hBridge1 : q11EdgeS002G003082P07LogY = N3.frac (-199753627329) (1999269628223) := rfl
  have hInt2 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199753627329 : Int) * (-199753627329 : Int) * (3997079046334932638137729 : Int) = (39901511631093015674241 : Int) * 1999269628223 * 1999269628223 := rfl
  have hBridge6 : (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) = N3.frac (39901511631093015674241) (3997079046334932638137729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P07LogY ^ 2) = (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) := pow_two q11EdgeS002G003082P07LogY
  have hBridge8 : (q11EdgeS002G003082P07LogY ^ 2) = N3.frac (39901511631093015674241) (3997079046334932638137729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39901511631093015674241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3997079046334932638137729 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G003082P07LogY ^ 2) * q11EdgeS002G003082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082P07LogY ^ 2) * q11EdgeS002G003082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082P07LogY ^ 2) * q11EdgeS002G003082P07LogH6)) = q11EdgeS002G003082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P07LogY ^ 2) 5 0 q11EdgeS002G003082P07LogH6 q11EdgeS002G003082P07LogH5 q11EdgeS002G003082P07LogH6_exact hBridge32
theorem q11EdgeS002G003082P07LogH4_exact : hsum (q11EdgeS002G003082P07LogY ^ 2) 4 2 = q11EdgeS002G003082P07LogH4 := by
  have hBridge1 : q11EdgeS002G003082P07LogY = N3.frac (-199753627329) (1999269628223) := rfl
  have hInt2 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199753627329 : Int) * (-199753627329 : Int) * (3997079046334932638137729 : Int) = (39901511631093015674241 : Int) * 1999269628223 * 1999269628223 := rfl
  have hBridge6 : (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) = N3.frac (39901511631093015674241) (3997079046334932638137729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P07LogY ^ 2) = (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) := pow_two q11EdgeS002G003082P07LogY
  have hBridge8 : (q11EdgeS002G003082P07LogY ^ 2) = N3.frac (39901511631093015674241) (3997079046334932638137729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P07LogH4 = N3.frac (44326983114364096160583188) (395710825587158331175635171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43967869509684259019515019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39901511631093015674241 : Int) * (1 : Int) * (43967869509684259019515019 : Int) = (39901511631093015674241 : Int) * 3997079046334932638137729 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G003082P07LogY ^ 2) * q11EdgeS002G003082P07LogH5) = N3.frac (39901511631093015674241) (43967869509684259019515019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43967869509684259019515019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (395710825587158331175635171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43967869509684259019515019 + (39901511631093015674241 : Int) * 9) * (395710825587158331175635171 : Int) = (44326983114364096160583188 : Int) * 9 * 43967869509684259019515019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082P07LogY ^ 2) * q11EdgeS002G003082P07LogH5)) = N3.frac (44326983114364096160583188) (395710825587158331175635171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (395710825587158331175635171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (395710825587158331175635171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44326983114364096160583188 : Int) * 395710825587158331175635171 = (44326983114364096160583188 : Int) * 395710825587158331175635171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082P07LogY ^ 2) * q11EdgeS002G003082P07LogH5)) = q11EdgeS002G003082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P07LogY ^ 2) 4 1 q11EdgeS002G003082P07LogH5 q11EdgeS002G003082P07LogH4 q11EdgeS002G003082P07LogH5_exact hBridge32
theorem q11EdgeS002G003082P07LogH3_exact : hsum (q11EdgeS002G003082P07LogY ^ 2) 3 3 = q11EdgeS002G003082P07LogH3 := by
  have hBridge1 : q11EdgeS002G003082P07LogY = N3.frac (-199753627329) (1999269628223) := rfl
  have hInt2 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199753627329 : Int) * (-199753627329 : Int) * (3997079046334932638137729 : Int) = (39901511631093015674241 : Int) * 1999269628223 * 1999269628223 := rfl
  have hBridge6 : (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) = N3.frac (39901511631093015674241) (3997079046334932638137729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P07LogY ^ 2) = (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) := pow_two q11EdgeS002G003082P07LogY
  have hBridge8 : (q11EdgeS002G003082P07LogY ^ 2) = N3.frac (39901511631093015674241) (3997079046334932638137729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P07LogH3 = N3.frac (25302673726801446377974887848465770107485353639505) (175743049929147520331113953647372636104788906051851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P07LogH4 = N3.frac (44326983114364096160583188) (395710825587158331175635171) := rfl
  have hInt19 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (395710825587158331175635171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175743049929147520331113953647372636104788906051851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39901511631093015674241 : Int) * (44326983114364096160583188 : Int) * (175743049929147520331113953647372636104788906051851 : Int) = (196523736923229187815751613126822092515509917812 : Int) * 3997079046334932638137729 * 395710825587158331175635171 := rfl
  have hBridge23 : ((q11EdgeS002G003082P07LogY ^ 2) * q11EdgeS002G003082P07LogH4) = N3.frac (196523736923229187815751613126822092515509917812) (175743049929147520331113953647372636104788906051851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175743049929147520331113953647372636104788906051851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (175743049929147520331113953647372636104788906051851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175743049929147520331113953647372636104788906051851 + (196523736923229187815751613126822092515509917812 : Int) * 7) * (175743049929147520331113953647372636104788906051851 : Int) = (25302673726801446377974887848465770107485353639505 : Int) * 7 * 175743049929147520331113953647372636104788906051851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082P07LogY ^ 2) * q11EdgeS002G003082P07LogH4)) = N3.frac (25302673726801446377974887848465770107485353639505) (175743049929147520331113953647372636104788906051851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175743049929147520331113953647372636104788906051851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175743049929147520331113953647372636104788906051851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25302673726801446377974887848465770107485353639505 : Int) * 175743049929147520331113953647372636104788906051851 = (25302673726801446377974887848465770107485353639505 : Int) * 175743049929147520331113953647372636104788906051851 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082P07LogY ^ 2) * q11EdgeS002G003082P07LogH4)) = q11EdgeS002G003082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P07LogY ^ 2) 3 2 q11EdgeS002G003082P07LogH4 q11EdgeS002G003082P07LogH3 q11EdgeS002G003082P07LogH4_exact hBridge32
theorem q11EdgeS002G003082P07LogH2_exact : hsum (q11EdgeS002G003082P07LogY ^ 2) 2 4 = q11EdgeS002G003082P07LogH2 := by
  have hBridge1 : q11EdgeS002G003082P07LogY = N3.frac (-199753627329) (1999269628223) := rfl
  have hInt2 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199753627329 : Int) * (-199753627329 : Int) * (3997079046334932638137729 : Int) = (39901511631093015674241 : Int) * 1999269628223 * 1999269628223 := rfl
  have hBridge6 : (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) = N3.frac (39901511631093015674241) (3997079046334932638137729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P07LogY ^ 2) = (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) := pow_two q11EdgeS002G003082P07LogY
  have hBridge8 : (q11EdgeS002G003082P07LogY ^ 2) = N3.frac (39901511631093015674241) (3997079046334932638137729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P07LogH2 = N3.frac (707506937060828019377170503973871919694515980933870270108265420858695839904) (3512294312053947107527472862807393127648215145673031000746515457272766931895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P07LogH3 = N3.frac (25302673726801446377974887848465770107485353639505) (175743049929147520331113953647372636104788906051851) := rfl
  have hInt19 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175743049929147520331113953647372636104788906051851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (702458862410789421505494572561478625529643029134606200149303091454553386379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39901511631093015674241 : Int) * (25302673726801446377974887848465770107485353639505 : Int) * (702458862410789421505494572561478625529643029134606200149303091454553386379 : Int) = (1009614930007719574335186282478658832974590359852813991792465880828490705 : Int) * 3997079046334932638137729 * 175743049929147520331113953647372636104788906051851 := rfl
  have hBridge23 : ((q11EdgeS002G003082P07LogY ^ 2) * q11EdgeS002G003082P07LogH3) = N3.frac (1009614930007719574335186282478658832974590359852813991792465880828490705) (702458862410789421505494572561478625529643029134606200149303091454553386379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (702458862410789421505494572561478625529643029134606200149303091454553386379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3512294312053947107527472862807393127648215145673031000746515457272766931895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 702458862410789421505494572561478625529643029134606200149303091454553386379 + (1009614930007719574335186282478658832974590359852813991792465880828490705 : Int) * 5) * (3512294312053947107527472862807393127648215145673031000746515457272766931895 : Int) = (707506937060828019377170503973871919694515980933870270108265420858695839904 : Int) * 5 * 702458862410789421505494572561478625529643029134606200149303091454553386379 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082P07LogY ^ 2) * q11EdgeS002G003082P07LogH3)) = N3.frac (707506937060828019377170503973871919694515980933870270108265420858695839904) (3512294312053947107527472862807393127648215145673031000746515457272766931895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3512294312053947107527472862807393127648215145673031000746515457272766931895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3512294312053947107527472862807393127648215145673031000746515457272766931895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (707506937060828019377170503973871919694515980933870270108265420858695839904 : Int) * 3512294312053947107527472862807393127648215145673031000746515457272766931895 = (707506937060828019377170503973871919694515980933870270108265420858695839904 : Int) * 3512294312053947107527472862807393127648215145673031000746515457272766931895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082P07LogY ^ 2) * q11EdgeS002G003082P07LogH3)) = q11EdgeS002G003082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P07LogY ^ 2) 2 3 q11EdgeS002G003082P07LogH3 q11EdgeS002G003082P07LogH2 q11EdgeS002G003082P07LogH3_exact hBridge32
theorem q11EdgeS002G003082P07LogH1_exact : hsum (q11EdgeS002G003082P07LogY ^ 2) 1 5 = q11EdgeS002G003082P07LogH1 := by
  have hBridge1 : q11EdgeS002G003082P07LogY = N3.frac (-199753627329) (1999269628223) := rfl
  have hInt2 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199753627329 : Int) * (-199753627329 : Int) * (3997079046334932638137729 : Int) = (39901511631093015674241 : Int) * 1999269628223 * 1999269628223 := rfl
  have hBridge6 : (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) = N3.frac (39901511631093015674241) (3997079046334932638137729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P07LogY ^ 2) = (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) := pow_two q11EdgeS002G003082P07LogY
  have hBridge8 : (q11EdgeS002G003082P07LogY ^ 2) = N3.frac (39901511631093015674241) (3997079046334932638137729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P07LogH1 = N3.frac (14123609788106834075156088415330295111746542518677214546907851207405204609512001295069961442831105047) (42116753997816597614828217406807764086979682782412189989605972622342888864099523540930438817318899365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P07LogH2 = N3.frac (707506937060828019377170503973871919694515980933870270108265420858695839904) (3512294312053947107527472862807393127648215145673031000746515457272766931895) := rfl
  have hInt19 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3512294312053947107527472862807393127648215145673031000746515457272766931895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14038917999272199204942739135602588028993227594137396663201990874114296288033174513643479605772966455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39901511631093015674241 : Int) * (707506937060828019377170503973871919694515980933870270108265420858695839904 : Int) * (14038917999272199204942739135602588028993227594137396663201990874114296288033174513643479605772966455 : Int) = (28230596278211623404449759909235694251104974846605961235286777763636107159608927142160612352712864 : Int) * 3997079046334932638137729 * 3512294312053947107527472862807393127648215145673031000746515457272766931895 := rfl
  have hBridge23 : ((q11EdgeS002G003082P07LogY ^ 2) * q11EdgeS002G003082P07LogH2) = N3.frac (28230596278211623404449759909235694251104974846605961235286777763636107159608927142160612352712864) (14038917999272199204942739135602588028993227594137396663201990874114296288033174513643479605772966455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14038917999272199204942739135602588028993227594137396663201990874114296288033174513643479605772966455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42116753997816597614828217406807764086979682782412189989605972622342888864099523540930438817318899365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14038917999272199204942739135602588028993227594137396663201990874114296288033174513643479605772966455 + (28230596278211623404449759909235694251104974846605961235286777763636107159608927142160612352712864 : Int) * 3) * (42116753997816597614828217406807764086979682782412189989605972622342888864099523540930438817318899365 : Int) = (14123609788106834075156088415330295111746542518677214546907851207405204609512001295069961442831105047 : Int) * 3 * 14038917999272199204942739135602588028993227594137396663201990874114296288033174513643479605772966455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082P07LogY ^ 2) * q11EdgeS002G003082P07LogH2)) = N3.frac (14123609788106834075156088415330295111746542518677214546907851207405204609512001295069961442831105047) (42116753997816597614828217406807764086979682782412189989605972622342888864099523540930438817318899365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42116753997816597614828217406807764086979682782412189989605972622342888864099523540930438817318899365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42116753997816597614828217406807764086979682782412189989605972622342888864099523540930438817318899365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14123609788106834075156088415330295111746542518677214546907851207405204609512001295069961442831105047 : Int) * 42116753997816597614828217406807764086979682782412189989605972622342888864099523540930438817318899365 = (14123609788106834075156088415330295111746542518677214546907851207405204609512001295069961442831105047 : Int) * 42116753997816597614828217406807764086979682782412189989605972622342888864099523540930438817318899365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082P07LogY ^ 2) * q11EdgeS002G003082P07LogH2)) = q11EdgeS002G003082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P07LogY ^ 2) 1 4 q11EdgeS002G003082P07LogH2 q11EdgeS002G003082P07LogH1 q11EdgeS002G003082P07LogH2_exact hBridge32
theorem q11EdgeS002G003082P07LogH0_exact : hsum (q11EdgeS002G003082P07LogY ^ 2) 0 6 = q11EdgeS002G003082P07LogH0 := by
  have hBridge1 : q11EdgeS002G003082P07LogY = N3.frac (-199753627329) (1999269628223) := rfl
  have hInt2 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199753627329 : Int) * (-199753627329 : Int) * (3997079046334932638137729 : Int) = (39901511631093015674241 : Int) * 1999269628223 * 1999269628223 := rfl
  have hBridge6 : (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) = N3.frac (39901511631093015674241) (3997079046334932638137729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P07LogY ^ 2) = (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) := pow_two q11EdgeS002G003082P07LogY
  have hBridge8 : (q11EdgeS002G003082P07LogY ^ 2) = N3.frac (39901511631093015674241) (3997079046334932638137729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P07LogH0 = N3.frac (56302516094849630535312496570442394404769805294912100870382237282405074207997533649693762814717726584743185786505107787878804) (56114664968105242534509968125655992175990043539020911696359036830577067337278156571711040331586963558991744416482163186880695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P07LogH1 = N3.frac (14123609788106834075156088415330295111746542518677214546907851207405204609512001295069961442831105047) (42116753997816597614828217406807764086979682782412189989605972622342888864099523540930438817318899365) := rfl
  have hInt19 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42116753997816597614828217406807764086979682782412189989605972622342888864099523540930438817318899365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56114664968105242534509968125655992175990043539020911696359036830577067337278156571711040331586963558991744416482163186880695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39901511631093015674241 : Int) * (14123609788106834075156088415330295111746542518677214546907851207405204609512001295069961442831105047 : Int) * (56114664968105242534509968125655992175990043539020911696359036830577067337278156571711040331586963558991744416482163186880695 : Int) = (187851126744388000802528444786402228779761755891189174023200451828006870719377077982722483130763025751441370022944600998109 : Int) * 3997079046334932638137729 * 42116753997816597614828217406807764086979682782412189989605972622342888864099523540930438817318899365 := rfl
  have hBridge23 : ((q11EdgeS002G003082P07LogY ^ 2) * q11EdgeS002G003082P07LogH1) = N3.frac (187851126744388000802528444786402228779761755891189174023200451828006870719377077982722483130763025751441370022944600998109) (56114664968105242534509968125655992175990043539020911696359036830577067337278156571711040331586963558991744416482163186880695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56114664968105242534509968125655992175990043539020911696359036830577067337278156571711040331586963558991744416482163186880695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56114664968105242534509968125655992175990043539020911696359036830577067337278156571711040331586963558991744416482163186880695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56114664968105242534509968125655992175990043539020911696359036830577067337278156571711040331586963558991744416482163186880695 + (187851126744388000802528444786402228779761755891189174023200451828006870719377077982722483130763025751441370022944600998109 : Int) * 1) * (56114664968105242534509968125655992175990043539020911696359036830577067337278156571711040331586963558991744416482163186880695 : Int) = (56302516094849630535312496570442394404769805294912100870382237282405074207997533649693762814717726584743185786505107787878804 : Int) * 1 * 56114664968105242534509968125655992175990043539020911696359036830577067337278156571711040331586963558991744416482163186880695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082P07LogY ^ 2) * q11EdgeS002G003082P07LogH1)) = N3.frac (56302516094849630535312496570442394404769805294912100870382237282405074207997533649693762814717726584743185786505107787878804) (56114664968105242534509968125655992175990043539020911696359036830577067337278156571711040331586963558991744416482163186880695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56114664968105242534509968125655992175990043539020911696359036830577067337278156571711040331586963558991744416482163186880695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56114664968105242534509968125655992175990043539020911696359036830577067337278156571711040331586963558991744416482163186880695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56302516094849630535312496570442394404769805294912100870382237282405074207997533649693762814717726584743185786505107787878804 : Int) * 56114664968105242534509968125655992175990043539020911696359036830577067337278156571711040331586963558991744416482163186880695 = (56302516094849630535312496570442394404769805294912100870382237282405074207997533649693762814717726584743185786505107787878804 : Int) * 56114664968105242534509968125655992175990043539020911696359036830577067337278156571711040331586963558991744416482163186880695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082P07LogY ^ 2) * q11EdgeS002G003082P07LogH1)) = q11EdgeS002G003082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P07LogY ^ 2) 0 5 q11EdgeS002G003082P07LogH1 q11EdgeS002G003082P07LogH0 q11EdgeS002G003082P07LogH1_exact hBridge32
theorem q11EdgeS002G003082P07LogP0_exact : (q11EdgeS002G003082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G003082P07LogP0 := by
  have hBridge1 : q11EdgeS002G003082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G003082P07LogP1_exact : (q11EdgeS002G003082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G003082P07LogP1 := by
  have hBridge1 : q11EdgeS002G003082P07LogP1 = N3.frac (39901511631093015674241) (3997079046334932638137729) := rfl
  have hBridge2 : q11EdgeS002G003082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082P07LogY = N3.frac (-199753627329) (1999269628223) := rfl
  have hInt4 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199753627329 : Int) * (-199753627329 : Int) * (3997079046334932638137729 : Int) = (39901511631093015674241 : Int) * 1999269628223 * 1999269628223 := rfl
  have hBridge8 : (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) = N3.frac (39901511631093015674241) (3997079046334932638137729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P07LogY ^ 2) = (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) := pow_two q11EdgeS002G003082P07LogY
  have hBridge10 : (q11EdgeS002G003082P07LogY ^ 2) = N3.frac (39901511631093015674241) (3997079046334932638137729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39901511631093015674241 : Int) * (3997079046334932638137729 : Int) = (39901511631093015674241 : Int) * 1 * 3997079046334932638137729 := rfl
  have hBridge15 : (q11EdgeS002G003082P07LogP0 * (q11EdgeS002G003082P07LogY ^ 2)) = N3.frac (39901511631093015674241) (3997079046334932638137729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39901511631093015674241 : Int) * 3997079046334932638137729 = (39901511631093015674241 : Int) * 3997079046334932638137729 := rfl
  have hBridge19 : (q11EdgeS002G003082P07LogP0 * (q11EdgeS002G003082P07LogY ^ 2)) = q11EdgeS002G003082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P07LogY ^ 2) 0 q11EdgeS002G003082P07LogP0 q11EdgeS002G003082P07LogP1 q11EdgeS002G003082P07LogP0_exact hBridge19
theorem q11EdgeS002G003082P07LogP2_exact : (q11EdgeS002G003082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G003082P07LogP2 := by
  have hBridge1 : q11EdgeS002G003082P07LogP2 = N3.frac (1592130630446251212176193789109796507830926081) (15976640902649774575555813967942966918617173277441) := rfl
  have hBridge2 : q11EdgeS002G003082P07LogP1 = N3.frac (39901511631093015674241) (3997079046334932638137729) := rfl
  have hBridge3 : q11EdgeS002G003082P07LogY = N3.frac (-199753627329) (1999269628223) := rfl
  have hInt4 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199753627329 : Int) * (-199753627329 : Int) * (3997079046334932638137729 : Int) = (39901511631093015674241 : Int) * 1999269628223 * 1999269628223 := rfl
  have hBridge8 : (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) = N3.frac (39901511631093015674241) (3997079046334932638137729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P07LogY ^ 2) = (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) := pow_two q11EdgeS002G003082P07LogY
  have hBridge10 : (q11EdgeS002G003082P07LogY ^ 2) = N3.frac (39901511631093015674241) (3997079046334932638137729) := hBridge9.trans hBridge8
  have hInt11 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15976640902649774575555813967942966918617173277441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39901511631093015674241 : Int) * (39901511631093015674241 : Int) * (15976640902649774575555813967942966918617173277441 : Int) = (1592130630446251212176193789109796507830926081 : Int) * 3997079046334932638137729 * 3997079046334932638137729 := rfl
  have hBridge15 : (q11EdgeS002G003082P07LogP1 * (q11EdgeS002G003082P07LogY ^ 2)) = N3.frac (1592130630446251212176193789109796507830926081) (15976640902649774575555813967942966918617173277441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15976640902649774575555813967942966918617173277441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15976640902649774575555813967942966918617173277441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1592130630446251212176193789109796507830926081 : Int) * 15976640902649774575555813967942966918617173277441 = (1592130630446251212176193789109796507830926081 : Int) * 15976640902649774575555813967942966918617173277441 := rfl
  have hBridge19 : (q11EdgeS002G003082P07LogP1 * (q11EdgeS002G003082P07LogY ^ 2)) = q11EdgeS002G003082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P07LogY ^ 2) 1 q11EdgeS002G003082P07LogP1 q11EdgeS002G003082P07LogP2 q11EdgeS002G003082P07LogP1_exact hBridge19
theorem q11EdgeS002G003082P07LogP3_exact : (q11EdgeS002G003082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G003082P07LogP3 := by
  have hBridge1 : q11EdgeS002G003082P07LogP3 = N3.frac (63528418868970548567066951756685938707442003887876948936855646779521) (63859896582799038318681324778316238684513002648600563649936644677686671489) := rfl
  have hBridge2 : q11EdgeS002G003082P07LogP2 = N3.frac (1592130630446251212176193789109796507830926081) (15976640902649774575555813967942966918617173277441) := rfl
  have hBridge3 : q11EdgeS002G003082P07LogY = N3.frac (-199753627329) (1999269628223) := rfl
  have hInt4 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199753627329 : Int) * (-199753627329 : Int) * (3997079046334932638137729 : Int) = (39901511631093015674241 : Int) * 1999269628223 * 1999269628223 := rfl
  have hBridge8 : (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) = N3.frac (39901511631093015674241) (3997079046334932638137729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P07LogY ^ 2) = (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) := pow_two q11EdgeS002G003082P07LogY
  have hBridge10 : (q11EdgeS002G003082P07LogY ^ 2) = N3.frac (39901511631093015674241) (3997079046334932638137729) := hBridge9.trans hBridge8
  have hInt11 : (15976640902649774575555813967942966918617173277441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63859896582799038318681324778316238684513002648600563649936644677686671489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1592130630446251212176193789109796507830926081 : Int) * (39901511631093015674241 : Int) * (63859896582799038318681324778316238684513002648600563649936644677686671489 : Int) = (63528418868970548567066951756685938707442003887876948936855646779521 : Int) * 15976640902649774575555813967942966918617173277441 * 3997079046334932638137729 := rfl
  have hBridge15 : (q11EdgeS002G003082P07LogP2 * (q11EdgeS002G003082P07LogY ^ 2)) = N3.frac (63528418868970548567066951756685938707442003887876948936855646779521) (63859896582799038318681324778316238684513002648600563649936644677686671489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63859896582799038318681324778316238684513002648600563649936644677686671489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63859896582799038318681324778316238684513002648600563649936644677686671489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63528418868970548567066951756685938707442003887876948936855646779521 : Int) * 63859896582799038318681324778316238684513002648600563649936644677686671489 = (63528418868970548567066951756685938707442003887876948936855646779521 : Int) * 63859896582799038318681324778316238684513002648600563649936644677686671489 := rfl
  have hBridge19 : (q11EdgeS002G003082P07LogP2 * (q11EdgeS002G003082P07LogY ^ 2)) = q11EdgeS002G003082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P07LogY ^ 2) 2 q11EdgeS002G003082P07LogP2 q11EdgeS002G003082P07LogP3 q11EdgeS002G003082P07LogP2_exact hBridge19
theorem q11EdgeS002G003082P07LogP4_exact : (q11EdgeS002G003082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G003082P07LogP4 := by
  have hBridge1 : q11EdgeS002G003082P07LogP4 = N3.frac (2534879944405177347359834321283657234274586986358626015936773692312488430228436286086018561) (255253054532221803726231620647319782345331410802498121149127106802078114327875900248063265559508481) := rfl
  have hBridge2 : q11EdgeS002G003082P07LogP3 = N3.frac (63528418868970548567066951756685938707442003887876948936855646779521) (63859896582799038318681324778316238684513002648600563649936644677686671489) := rfl
  have hBridge3 : q11EdgeS002G003082P07LogY = N3.frac (-199753627329) (1999269628223) := rfl
  have hInt4 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199753627329 : Int) * (-199753627329 : Int) * (3997079046334932638137729 : Int) = (39901511631093015674241 : Int) * 1999269628223 * 1999269628223 := rfl
  have hBridge8 : (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) = N3.frac (39901511631093015674241) (3997079046334932638137729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P07LogY ^ 2) = (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) := pow_two q11EdgeS002G003082P07LogY
  have hBridge10 : (q11EdgeS002G003082P07LogY ^ 2) = N3.frac (39901511631093015674241) (3997079046334932638137729) := hBridge9.trans hBridge8
  have hInt11 : (63859896582799038318681324778316238684513002648600563649936644677686671489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (255253054532221803726231620647319782345331410802498121149127106802078114327875900248063265559508481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63528418868970548567066951756685938707442003887876948936855646779521 : Int) * (39901511631093015674241 : Int) * (255253054532221803726231620647319782345331410802498121149127106802078114327875900248063265559508481 : Int) = (2534879944405177347359834321283657234274586986358626015936773692312488430228436286086018561 : Int) * 63859896582799038318681324778316238684513002648600563649936644677686671489 * 3997079046334932638137729 := rfl
  have hBridge15 : (q11EdgeS002G003082P07LogP3 * (q11EdgeS002G003082P07LogY ^ 2)) = N3.frac (2534879944405177347359834321283657234274586986358626015936773692312488430228436286086018561) (255253054532221803726231620647319782345331410802498121149127106802078114327875900248063265559508481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (255253054532221803726231620647319782345331410802498121149127106802078114327875900248063265559508481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (255253054532221803726231620647319782345331410802498121149127106802078114327875900248063265559508481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2534879944405177347359834321283657234274586986358626015936773692312488430228436286086018561 : Int) * 255253054532221803726231620647319782345331410802498121149127106802078114327875900248063265559508481 = (2534879944405177347359834321283657234274586986358626015936773692312488430228436286086018561 : Int) * 255253054532221803726231620647319782345331410802498121149127106802078114327875900248063265559508481 := rfl
  have hBridge19 : (q11EdgeS002G003082P07LogP3 * (q11EdgeS002G003082P07LogY ^ 2)) = q11EdgeS002G003082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P07LogY ^ 2) 3 q11EdgeS002G003082P07LogP3 q11EdgeS002G003082P07LogP4 q11EdgeS002G003082P07LogP3_exact hBridge19
theorem q11EdgeS002G003082P07LogP5_exact : (q11EdgeS002G003082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G003082P07LogP5 := by
  have hBridge1 : q11EdgeS002G003082P07LogP5 = N3.frac (101145541585107600869444992479588694834260976478170342315148318712720295001529559646005922765024783974374655587201) (1020266635783731682445635784102836221381637155254925667206527942374128497041421028576564369665217519254395353026948421579649) := rfl
  have hBridge2 : q11EdgeS002G003082P07LogP4 = N3.frac (2534879944405177347359834321283657234274586986358626015936773692312488430228436286086018561) (255253054532221803726231620647319782345331410802498121149127106802078114327875900248063265559508481) := rfl
  have hBridge3 : q11EdgeS002G003082P07LogY = N3.frac (-199753627329) (1999269628223) := rfl
  have hInt4 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199753627329 : Int) * (-199753627329 : Int) * (3997079046334932638137729 : Int) = (39901511631093015674241 : Int) * 1999269628223 * 1999269628223 := rfl
  have hBridge8 : (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) = N3.frac (39901511631093015674241) (3997079046334932638137729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P07LogY ^ 2) = (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) := pow_two q11EdgeS002G003082P07LogY
  have hBridge10 : (q11EdgeS002G003082P07LogY ^ 2) = N3.frac (39901511631093015674241) (3997079046334932638137729) := hBridge9.trans hBridge8
  have hInt11 : (255253054532221803726231620647319782345331410802498121149127106802078114327875900248063265559508481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1020266635783731682445635784102836221381637155254925667206527942374128497041421028576564369665217519254395353026948421579649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2534879944405177347359834321283657234274586986358626015936773692312488430228436286086018561 : Int) * (39901511631093015674241 : Int) * (1020266635783731682445635784102836221381637155254925667206527942374128497041421028576564369665217519254395353026948421579649 : Int) = (101145541585107600869444992479588694834260976478170342315148318712720295001529559646005922765024783974374655587201 : Int) * 255253054532221803726231620647319782345331410802498121149127106802078114327875900248063265559508481 * 3997079046334932638137729 := rfl
  have hBridge15 : (q11EdgeS002G003082P07LogP4 * (q11EdgeS002G003082P07LogY ^ 2)) = N3.frac (101145541585107600869444992479588694834260976478170342315148318712720295001529559646005922765024783974374655587201) (1020266635783731682445635784102836221381637155254925667206527942374128497041421028576564369665217519254395353026948421579649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1020266635783731682445635784102836221381637155254925667206527942374128497041421028576564369665217519254395353026948421579649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1020266635783731682445635784102836221381637155254925667206527942374128497041421028576564369665217519254395353026948421579649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101145541585107600869444992479588694834260976478170342315148318712720295001529559646005922765024783974374655587201 : Int) * 1020266635783731682445635784102836221381637155254925667206527942374128497041421028576564369665217519254395353026948421579649 = (101145541585107600869444992479588694834260976478170342315148318712720295001529559646005922765024783974374655587201 : Int) * 1020266635783731682445635784102836221381637155254925667206527942374128497041421028576564369665217519254395353026948421579649 := rfl
  have hBridge19 : (q11EdgeS002G003082P07LogP4 * (q11EdgeS002G003082P07LogY ^ 2)) = q11EdgeS002G003082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P07LogY ^ 2) 4 q11EdgeS002G003082P07LogP4 q11EdgeS002G003082P07LogP5 q11EdgeS002G003082P07LogP4_exact hBridge19
theorem q11EdgeS002G003082P07LogP6_exact : (q11EdgeS002G003082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G003082P07LogP6 := by
  have hBridge1 : q11EdgeS002G003082P07LogP6 = N3.frac (4035860003991373233225674967318421180816324087113501309961214162614197092426264122428225264020289163945440877158771666490616658784989441) (4078086391565788291516727580150779235302675412262515439781801512844622659814503714827457332797878947397445323621099381612434975441510545839805477121) := rfl
  have hBridge2 : q11EdgeS002G003082P07LogP5 = N3.frac (101145541585107600869444992479588694834260976478170342315148318712720295001529559646005922765024783974374655587201) (1020266635783731682445635784102836221381637155254925667206527942374128497041421028576564369665217519254395353026948421579649) := rfl
  have hBridge3 : q11EdgeS002G003082P07LogY = N3.frac (-199753627329) (1999269628223) := rfl
  have hInt4 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199753627329 : Int) * (-199753627329 : Int) * (3997079046334932638137729 : Int) = (39901511631093015674241 : Int) * 1999269628223 * 1999269628223 := rfl
  have hBridge8 : (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) = N3.frac (39901511631093015674241) (3997079046334932638137729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P07LogY ^ 2) = (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) := pow_two q11EdgeS002G003082P07LogY
  have hBridge10 : (q11EdgeS002G003082P07LogY ^ 2) = N3.frac (39901511631093015674241) (3997079046334932638137729) := hBridge9.trans hBridge8
  have hInt11 : (1020266635783731682445635784102836221381637155254925667206527942374128497041421028576564369665217519254395353026948421579649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4078086391565788291516727580150779235302675412262515439781801512844622659814503714827457332797878947397445323621099381612434975441510545839805477121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101145541585107600869444992479588694834260976478170342315148318712720295001529559646005922765024783974374655587201 : Int) * (39901511631093015674241 : Int) * (4078086391565788291516727580150779235302675412262515439781801512844622659814503714827457332797878947397445323621099381612434975441510545839805477121 : Int) = (4035860003991373233225674967318421180816324087113501309961214162614197092426264122428225264020289163945440877158771666490616658784989441 : Int) * 1020266635783731682445635784102836221381637155254925667206527942374128497041421028576564369665217519254395353026948421579649 * 3997079046334932638137729 := rfl
  have hBridge15 : (q11EdgeS002G003082P07LogP5 * (q11EdgeS002G003082P07LogY ^ 2)) = N3.frac (4035860003991373233225674967318421180816324087113501309961214162614197092426264122428225264020289163945440877158771666490616658784989441) (4078086391565788291516727580150779235302675412262515439781801512844622659814503714827457332797878947397445323621099381612434975441510545839805477121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4078086391565788291516727580150779235302675412262515439781801512844622659814503714827457332797878947397445323621099381612434975441510545839805477121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4078086391565788291516727580150779235302675412262515439781801512844622659814503714827457332797878947397445323621099381612434975441510545839805477121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4035860003991373233225674967318421180816324087113501309961214162614197092426264122428225264020289163945440877158771666490616658784989441 : Int) * 4078086391565788291516727580150779235302675412262515439781801512844622659814503714827457332797878947397445323621099381612434975441510545839805477121 = (4035860003991373233225674967318421180816324087113501309961214162614197092426264122428225264020289163945440877158771666490616658784989441 : Int) * 4078086391565788291516727580150779235302675412262515439781801512844622659814503714827457332797878947397445323621099381612434975441510545839805477121 := rfl
  have hBridge19 : (q11EdgeS002G003082P07LogP5 * (q11EdgeS002G003082P07LogY ^ 2)) = q11EdgeS002G003082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P07LogY ^ 2) 5 q11EdgeS002G003082P07LogP5 q11EdgeS002G003082P07LogP6 q11EdgeS002G003082P07LogP5_exact hBridge19
def q11EdgeS002G003082P07LogPositive : QI := ⟨((541676199897 : Rat) / 1099511627776), ((135419049975 : Rat) / 274877906944)⟩
theorem q11EdgeS002G003082P07LogPositive_exact : logPos q11EdgeS002G003082P07LogArgument q11EdgeS002G003082P07LogK = q11EdgeS002G003082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G003082P07LogArgument q11EdgeS002G003082P07LogK q11EdgeS002G003082P07LogDown q11EdgeS002G003082P07LogUp q11EdgeS002G003082P07LogY q11EdgeS002G003082P07LogH0 q11EdgeS002G003082P07LogP6 q11EdgeS002G003082P07LogPositive
    q11EdgeS002G003082P07LogDown_exact q11EdgeS002G003082P07LogUp_exact q11EdgeS002G003082P07LogY_exact q11EdgeS002G003082P07LogH0_exact q11EdgeS002G003082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P07LogDown = N3.frac (899758000447) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082P07LogUp = N3.frac (14058718757) (17179869184) := rfl
  have hBridge6 : q11EdgeS002G003082P07LogY = N3.frac (-199753627329) (1999269628223) := rfl
  have hBridge7 : q11EdgeS002G003082P07LogH0 = N3.frac (56302516094849630535312496570442394404769805294912100870382237282405074207997533649693762814717726584743185786505107787878804) (56114664968105242534509968125655992175990043539020911696359036830577067337278156571711040331586963558991744416482163186880695) := rfl
  have hBridge8 : q11EdgeS002G003082P07LogP6 = N3.frac (4035860003991373233225674967318421180816324087113501309961214162614197092426264122428225264020289163945440877158771666490616658784989441) (4078086391565788291516727580150779235302675412262515439781801512844622659814503714827457332797878947397445323621099381612434975441510545839805477121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (899758000447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 899758000446 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G003082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1999269628223 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1999269628222 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-199753627329 : Int) * 1 < (0 : Int) * 1999269628223 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199753627328 rfl
  have hBridge16 : q11EdgeS002G003082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G003082P07LogY) = N3.frac (199753627329) (1999269628223) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-199753627329) (1999269628223))
  have hInt18 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (56114664968105242534509968125655992175990043539020911696359036830577067337278156571711040331586963558991744416482163186880695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (112188345368641970394706990222067835625683811133207921320602243826994177653949736637863515842716427278178873788266530468145783963705854985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-199753627329 : Int) * (56302516094849630535312496570442394404769805294912100870382237282405074207997533649693762814717726584743185786505107787878804 : Int) * (112188345368641970394706990222067835625683811133207921320602243826994177653949736637863515842716427278178873788266530468145783963705854985 : Int) = (-11246631817695617514244151214488740648592822466911762737074789959890792922162929168012065132266842832538906270769751058414918197634234516 : Int) * 1999269628223 * 56114664968105242534509968125655992175990043539020911696359036830577067337278156571711040331586963558991744416482163186880695 := rfl
  have hBridge22 : (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogH0) = N3.frac (-11246631817695617514244151214488740648592822466911762737074789959890792922162929168012065132266842832538906270769751058414918197634234516) (112188345368641970394706990222067835625683811133207921320602243826994177653949736637863515842716427278178873788266530468145783963705854985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (112188345368641970394706990222067835625683811133207921320602243826994177653949736637863515842716427278178873788266530468145783963705854985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (112188345368641970394706990222067835625683811133207921320602243826994177653949736637863515842716427278178873788266530468145783963705854985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11246631817695617514244151214488740648592822466911762737074789959890792922162929168012065132266842832538906270769751058414918197634234516 : Int) * (112188345368641970394706990222067835625683811133207921320602243826994177653949736637863515842716427278178873788266530468145783963705854985 : Int) = (-22493263635391235028488302428977481297185644933823525474149579919781585844325858336024130264533685665077812541539502116829836395268469032 : Int) * 1 * 112188345368641970394706990222067835625683811133207921320602243826994177653949736637863515842716427278178873788266530468145783963705854985 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogH0)) = N3.frac (-22493263635391235028488302428977481297185644933823525474149579919781585844325858336024130264533685665077812541539502116829836395268469032) (112188345368641970394706990222067835625683811133207921320602243826994177653949736637863515842716427278178873788266530468145783963705854985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4078086391565788291516727580150779235302675412262515439781801512844622659814503714827457332797878947397445323621099381612434975441510545839805477121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8153194263927009160426574293953618836047328108351322498571359654826047704252064244086343034335210627566249085575925280794828075624710924262681695558340802385983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (199753627329 : Int) * (4035860003991373233225674967318421180816324087113501309961214162614197092426264122428225264020289163945440877158771666490616658784989441 : Int) * (8153194263927009160426574293953618836047328108351322498571359654826047704252064244086343034335210627566249085575925280794828075624710924262681695558340802385983 : Int) = (806177675189309221360707277976208159029444125696956471994345689283193130405071331923250939939971473949574580264576143831570917334335934736714033089 : Int) * 1999269628223 * 4078086391565788291516727580150779235302675412262515439781801512844622659814503714827457332797878947397445323621099381612434975441510545839805477121 := rfl
  have hBridge32 : ((-q11EdgeS002G003082P07LogY) * q11EdgeS002G003082P07LogP6) = N3.frac (806177675189309221360707277976208159029444125696956471994345689283193130405071331923250939939971473949574580264576143831570917334335934736714033089) (8153194263927009160426574293953618836047328108351322498571359654826047704252064244086343034335210627566249085575925280794828075624710924262681695558340802385983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1999269628223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-199753627329 : Int) * (-199753627329 : Int) * (3997079046334932638137729 : Int) = (39901511631093015674241 : Int) * 1999269628223 * 1999269628223 := rfl
  have hBridge37 : (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) = N3.frac (39901511631093015674241) (3997079046334932638137729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G003082P07LogY ^ 2) = (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogY) := pow_two q11EdgeS002G003082P07LogY
  have hBridge39 : (q11EdgeS002G003082P07LogY ^ 2) = N3.frac (39901511631093015674241) (3997079046334932638137729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3997079046334932638137729 - (39901511631093015674241 : Int) * 1) * (3997079046334932638137729 : Int) = (3957177534703839622463488 : Int) * 1 * 3997079046334932638137729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G003082P07LogY ^ 2)) = N3.frac (3957177534703839622463488) (3997079046334932638137729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8153194263927009160426574293953618836047328108351322498571359654826047704252064244086343034335210627566249085575925280794828075624710924262681695558340802385983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3997079046334932638137729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8071803635425191926990836020612570882453103377691175849431276433934149812829116952211143736467596126747142448144048108990923484224028546007859105447260272459776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3957177534703839622463488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (806177675189309221360707277976208159029444125696956471994345689283193130405071331923250939939971473949574580264576143831570917334335934736714033089 : Int) * 3997079046334932638137729 * (8071803635425191926990836020612570882453103377691175849431276433934149812829116952211143736467596126747142448144048108990923484224028546007859105447260272459776 : Int) = (806177675189309221360707277976208159029444125696956471994345689283193130405071331923250939939971473949574580264576143831570917334335934736714033089 : Int) * 8153194263927009160426574293953618836047328108351322498571359654826047704252064244086343034335210627566249085575925280794828075624710924262681695558340802385983 * (3957177534703839622463488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G003082P07LogY) * q11EdgeS002G003082P07LogP6) / ((1 : Rat) - (q11EdgeS002G003082P07LogY ^ 2))) = N3.frac (806177675189309221360707277976208159029444125696956471994345689283193130405071331923250939939971473949574580264576143831570917334335934736714033089) (8071803635425191926990836020612570882453103377691175849431276433934149812829116952211143736467596126747142448144048108990923484224028546007859105447260272459776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8071803635425191926990836020612570882453103377691175849431276433934149812829116952211143736467596126747142448144048108990923484224028546007859105447260272459776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4035901817712595963495418010306285441226551688845587924715638216967074906414558476105571868233798063373571224072024054495461742112014273003929552723630136229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (806177675189309221360707277976208159029444125696956471994345689283193130405071331923250939939971473949574580264576143831570917334335934736714033089 : Int) * (4035901817712595963495418010306285441226551688845587924715638216967074906414558476105571868233798063373571224072024054495461742112014273003929552723630136229888 : Int) = (806177675189309221360707277976208159029444125696956471994345689283193130405071331923250939939971473949574580264576143831570917334335934736714033089 : Int) * 1 * 8071803635425191926990836020612570882453103377691175849431276433934149812829116952211143736467596126747142448144048108990923484224028546007859105447260272459776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G003082P07LogY) * q11EdgeS002G003082P07LogP6) / ((1 : Rat) - (q11EdgeS002G003082P07LogY ^ 2)))) = N3.frac (806177675189309221360707277976208159029444125696956471994345689283193130405071331923250939939971473949574580264576143831570917334335934736714033089) (4035901817712595963495418010306285441226551688845587924715638216967074906414558476105571868233798063373571224072024054495461742112014273003929552723630136229888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G003082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G003082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G003082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G003082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((14058718757 : Int) * 1099511627776 - (899758000447 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G003082P07LogUp - q11EdgeS002G003082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (899758000447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (899758000447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (899758000447 : Int) = (1 : Int) * 1099511627776 * (899758000447 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G003082P07LogUp - q11EdgeS002G003082P07LogDown) / q11EdgeS002G003082P07LogDown) = N3.frac (1) (899758000447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (112188345368641970394706990222067835625683811133207921320602243826994177653949736637863515842716427278178873788266530468145783963705854985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4035901817712595963495418010306285441226551688845587924715638216967074906414558476105571868233798063373571224072024054495461742112014273003929552723630136229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (221974599974192777992247990566845699267460342886507335859360101933189119852800716185806452752858893485546417323961322997250395816160785015216125399799657492643840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22493263635391235028488302428977481297185644933823525474149579919781585844325858336024130264533685665077812541539502116829836395268469032 : Int) * 4035901817712595963495418010306285441226551688845587924715638216967074906414558476105571868233798063373571224072024054495461742112014273003929552723630136229888 - (806177675189309221360707277976208159029444125696956471994345689283193130405071331923250939939971473949574580264576143831570917334335934736714033089 : Int) * 112188345368641970394706990222067835625683811133207921320602243826994177653949736637863515842716427278178873788266530468145783963705854985) * (221974599974192777992247990566845699267460342886507335859360101933189119852800716185806452752858893485546417323961322997250395816160785015216125399799657492643840 : Int) = (-44504918770114846142312027414250788067811386527922869713163313004768700496520180714008229823540705880086233213100693917726591453652087498402366541996408311171703 : Int) * 112188345368641970394706990222067835625683811133207921320602243826994177653949736637863515842716427278178873788266530468145783963705854985 * 4035901817712595963495418010306285441226551688845587924715638216967074906414558476105571868233798063373571224072024054495461742112014273003929552723630136229888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P07LogY) * q11EdgeS002G003082P07LogP6) / ((1 : Rat) - (q11EdgeS002G003082P07LogY ^ 2))))) = N3.frac (-44504918770114846142312027414250788067811386527922869713163313004768700496520180714008229823540705880086233213100693917726591453652087498402366541996408311171703) (221974599974192777992247990566845699267460342886507335859360101933189119852800716185806452752858893485546417323961322997250395816160785015216125399799657492643840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G003082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (221974599974192777992247990566845699267460342886507335859360101933189119852800716185806452752858893485546417323961322997250395816160785015216125399799657492643840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (21169147488993909644341277176556177069421800888682111345230112260168945298461982363300938868795289372019426090618259715771712857833937169572460689525571584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-44504918770114846142312027414250788067811386527922869713163313004768700496520180714008229823540705880086233213100693917726591453652087498402366541996408311171703 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 221974599974192777992247990566845699267460342886507335859360101933189119852800716185806452752858893485546417323961322997250395816160785015216125399799657492643840) * (21169147488993909644341277176556177069421800888682111345230112260168945298461982363300938868795289372019426090618259715771712857833937169572460689525571584000000000000000000000 : Int) = (10429015098373278309311380805540180109015057392473846638148048720068322964547623862239672035847403271457233548947408467547225980190239885996515358330527041906255482187297572153 : Int) * 221974599974192777992247990566845699267460342886507335859360101933189119852800716185806452752858893485546417323961322997250395816160785015216125399799657492643840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P07LogY) * q11EdgeS002G003082P07LogP6) / ((1 : Rat) - (q11EdgeS002G003082P07LogY ^ 2))))) + ((q11EdgeS002G003082P07LogK : Rat) * L2.lo)) = N3.frac (10429015098373278309311380805540180109015057392473846638148048720068322964547623862239672035847403271457233548947408467547225980190239885996515358330527041906255482187297572153) (21169147488993909644341277176556177069421800888682111345230112260168945298461982363300938868795289372019426090618259715771712857833937169572460689525571584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (112188345368641970394706990222067835625683811133207921320602243826994177653949736637863515842716427278178873788266530468145783963705854985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4035901817712595963495418010306285441226551688845587924715638216967074906414558476105571868233798063373571224072024054495461742112014273003929552723630136229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (221974599974192777992247990566845699267460342886507335859360101933189119852800716185806452752858893485546417323961322997250395816160785015216125399799657492643840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22493263635391235028488302428977481297185644933823525474149579919781585844325858336024130264533685665077812541539502116829836395268469032 : Int) * 4035901817712595963495418010306285441226551688845587924715638216967074906414558476105571868233798063373571224072024054495461742112014273003929552723630136229888 + (806177675189309221360707277976208159029444125696956471994345689283193130405071331923250939939971473949574580264576143831570917334335934736714033089 : Int) * 112188345368641970394706990222067835625683811133207921320602243826994177653949736637863515842716427278178873788266530468145783963705854985) * (221974599974192777992247990566845699267460342886507335859360101933189119852800716185806452752858893485546417323961322997250395816160785015216125399799657492643840 : Int) = (-44504918770026166598041203399901110267234003630429630859336647792849322470699029469663671977029148276692836350966240713897488077830614697495589589175369767531913 : Int) * 112188345368641970394706990222067835625683811133207921320602243826994177653949736637863515842716427278178873788266530468145783963705854985 * 4035901817712595963495418010306285441226551688845587924715638216967074906414558476105571868233798063373571224072024054495461742112014273003929552723630136229888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P07LogY) * q11EdgeS002G003082P07LogP6) / ((1 : Rat) - (q11EdgeS002G003082P07LogY ^ 2))))) = N3.frac (-44504918770026166598041203399901110267234003630429630859336647792849322470699029469663671977029148276692836350966240713897488077830614697495589589175369767531913) (221974599974192777992247990566845699267460342886507335859360101933189119852800716185806452752858893485546417323961322997250395816160785015216125399799657492643840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (221974599974192777992247990566845699267460342886507335859360101933189119852800716185806452752858893485546417323961322997250395816160785015216125399799657492643840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (899758000447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (221974599974192777992247990566845699267460342886507335859360101933189119852800716185806452752858893485546417323961322997250395816160785015216125399799657492643840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-44504918770026166598041203399901110267234003630429630859336647792849322470699029469663671977029148276692836350966240713897488077830614697495589589175369767531913 : Int) * 899758000447 + (1 : Int) * 221974599974192777992247990566845699267460342886507335859360101933189119852800716185806452752858893485546417323961322997250395816160785015216125399799657492643840) * (221974599974192777992247990566845699267460342886507335859360101933189119852800716185806452752858893485546417323961322997250395816160785015216125399799657492643840 : Int) = (-44504918769779461817573660192590637699166740587098653238112318207369577053349316637660534377496380637214541344265829548529825292861872957010777865335731459405193 : Int) * 221974599974192777992247990566845699267460342886507335859360101933189119852800716185806452752858893485546417323961322997250395816160785015216125399799657492643840 * 899758000447 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P07LogY) * q11EdgeS002G003082P07LogP6) / ((1 : Rat) - (q11EdgeS002G003082P07LogY ^ 2))))) + ((q11EdgeS002G003082P07LogUp - q11EdgeS002G003082P07LogDown) / q11EdgeS002G003082P07LogDown)) = N3.frac (-44504918769779461817573660192590637699166740587098653238112318207369577053349316637660534377496380637214541344265829548529825292861872957010777865335731459405193) (221974599974192777992247990566845699267460342886507335859360101933189119852800716185806452752858893485546417323961322997250395816160785015216125399799657492643840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G003082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (221974599974192777992247990566845699267460342886507335859360101933189119852800716185806452752858893485546417323961322997250395816160785015216125399799657492643840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (21169147488993909644341277176556177069421800888682111345230112260168945298461982363300938868795289372019426090618259715771712857833937169572460689525571584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-44504918769779461817573660192590637699166740587098653238112318207369577053349316637660534377496380637214541344265829548529825292861872957010777865335731459405193 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 221974599974192777992247990566845699267460342886507335859360101933189119852800716185806452752858893485546417323961322997250395816160785015216125399799657492643840) * (21169147488993909644341277176556177069421800888682111345230112260168945298461982363300938868795289372019426090618259715771712857833937169572460689525571584000000000000000000000 : Int) = (10429015098405263050995373365129026615766775334844362668871473168108868502403747231292643357515754059483804662685251338515311515059832158219877238869165885135713921575553612487 : Int) * 221974599974192777992247990566845699267460342886507335859360101933189119852800716185806452752858893485546417323961322997250395816160785015216125399799657492643840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P07LogY) * q11EdgeS002G003082P07LogP6) / ((1 : Rat) - (q11EdgeS002G003082P07LogY ^ 2))))) + ((q11EdgeS002G003082P07LogUp - q11EdgeS002G003082P07LogDown) / q11EdgeS002G003082P07LogDown)) + ((q11EdgeS002G003082P07LogK : Rat) * L2.hi)) = N3.frac (10429015098405263050995373365129026615766775334844362668871473168108868502403747231292643357515754059483804662685251338515311515059832158219877238869165885135713921575553612487) (21169147488993909644341277176556177069421800888682111345230112260168945298461982363300938868795289372019426090618259715771712857833937169572460689525571584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (21169147488993909644341277176556177069421800888682111345230112260168945298461982363300938868795289372019426090618259715771712857833937169572460689525571584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (541676199897 : Int) * 21169147488993909644341277176556177069421800888682111345230112260168945298461982363300938868795289372019426090618259715771712857833937169572460689525571584000000000000000000000 ≤ (10429015098373278309311380805540180109015057392473846638148048720068322964547623862239672035847403271457233548947408467547225980190239885996515358330527041906255482187297572153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15543395608667696365158018329111821305477618691468440177451056202888766965833941717631973092696213344008769450995370034146894504078667016153742250366204368679326468437838921728 rfl
  have hInt115 : (10429015098373278309311380805540180109015057392473846638148048720068322964547623862239672035847403271457233548947408467547225980190239885996515358330527041906255482187297572153 : Int) * 1099511627776 < ((541676199897 : Int)+1) * 21169147488993909644341277176556177069421800888682111345230112260168945298461982363300938868795289372019426090618259715771712857833937169572460689525571584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5625751880326213279183258847444355763944182197213671167779056057280178332628040645668965776099076028010656639622889681624818353755270153418718439159367215320673531562161078271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P07LogY) * q11EdgeS002G003082P07LogP6) / ((1 : Rat) - (q11EdgeS002G003082P07LogY ^ 2))))) + ((q11EdgeS002G003082P07LogK : Rat) * L2.lo))) = N3.frac (541676199897) 1099511627776 := root129_rdn_cert (541676199897 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (21169147488993909644341277176556177069421800888682111345230112260168945298461982363300938868795289372019426090618259715771712857833937169572460689525571584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((541676199900 : Int)-1) * 21169147488993909644341277176556177069421800888682111345230112260168945298461982363300938868795289372019426090618259715771712857833937169572460689525571584000000000000000000000 < (10429015098405263050995373365129026615766775334844362668871473168108868502403747231292643357515754059483804662685251338515311515059832158219877238869165885135713921575553612487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8372696023641415672680763908792236266865457963919059205005389657790511165415658448044570319573170605686768058795709993468475906149924603156071053918586567401359033938489638911 rfl
  have hInt119 : (10429015098405263050995373365129026615766775334844362668871473168108868502403747231292643357515754059483804662685251338515311515059832158219877238869165885135713921575553612487 : Int) * 1099511627776 ≤ (541676199900 : Int) * 21169147488993909644341277176556177069421800888682111345230112260168945298461982363300938868795289372019426090618259715771712857833937169572460689525571584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12796451465352493971660513267763940802556342924763052140224722602378434133046323915256368549222118766332658031822549722303236951684012566416389635606985016598640966061510361088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P07LogY) * q11EdgeS002G003082P07LogP6) / ((1 : Rat) - (q11EdgeS002G003082P07LogY ^ 2))))) + ((q11EdgeS002G003082P07LogUp - q11EdgeS002G003082P07LogDown) / q11EdgeS002G003082P07LogDown)) + ((q11EdgeS002G003082P07LogK : Rat) * L2.hi))) = N3.frac (541676199900) 1099511627776 := root129_rup_cert (541676199900 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G003082P07LogPositive.lo = N3.frac (541676199897) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G003082P07LogPositive.hi = N3.frac (135419049975) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (541676199897 : Int) * 1099511627776 = (541676199897 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P07LogY) * q11EdgeS002G003082P07LogP6) / ((1 : Rat) - (q11EdgeS002G003082P07LogY ^ 2))))) + ((q11EdgeS002G003082P07LogK : Rat) * L2.lo))) = q11EdgeS002G003082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (541676199900 : Int) * 274877906944 = (135419049975 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G003082P07LogY * q11EdgeS002G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P07LogY) * q11EdgeS002G003082P07LogP6) / ((1 : Rat) - (q11EdgeS002G003082P07LogY ^ 2))))) + ((q11EdgeS002G003082P07LogUp - q11EdgeS002G003082P07LogDown) / q11EdgeS002G003082P07LogDown)) + ((q11EdgeS002G003082P07LogK : Rat) * L2.hi))) = q11EdgeS002G003082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G003082P07LogValue : QI := ⟨((541676199897 : Rat) / 1099511627776), ((135419049975 : Rat) / 274877906944)⟩
theorem q11EdgeS002G003082P07LogValue_exact : logI q11EdgeS002G003082P07LogArgument = q11EdgeS002G003082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G003082P07LogArgument q11EdgeS002G003082P07LogK q11EdgeS002G003082P07LogPositive q11EdgeS002G003082P07LogValue q11EdgeS002G003082P07LogK_exact q11EdgeS002G003082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P07LogArgument = N3.frac (40286633394977685089240413595070112020409) (24615297579855396340947542382501094140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24615297579855396340947542382501094140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24615297579855396340947542382501094140624 rfl
  have hInt7 : (0 : Int) * 24615297579855396340947542382501094140625 < (40286633394977685089240413595070112020409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40286633394977685089240413595070112020408 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G003082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082P07LogPositive.lo = N3.frac (541676199897) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G003082P07LogPositive.hi = N3.frac (135419049975) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G003082P07LogValue.lo = N3.frac (541676199897) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G003082P07LogValue.hi = N3.frac (135419049975) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (541676199897 : Int) * 1099511627776 = (541676199897 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G003082P07LogPositive.lo = q11EdgeS002G003082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (135419049975 : Int) * 274877906944 = (135419049975 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G003082P07LogPositive.hi = q11EdgeS002G003082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G003082P07AtanMagnitude : Rat := ((199399267283044743403 : Rat) / 22947017278125000000)
def q11EdgeS002G003082P07AtanReduced : Rat := ((22947017278125000000 : Rat) / 199399267283044743403)
def q11EdgeS002G003082P07AtanRatio : Rat := ((22947017278125000000 : Rat) / 199399267283044743403)
def q11EdgeS002G003082P07AtanDown : Rat := ((15816577879 : Rat) / 137438953472)
def q11EdgeS002G003082P07AtanUp : Rat := ((126532623033 : Rat) / 1099511627776)
def q11EdgeS002G003082P07AtanIndex : Nat := 0
theorem q11EdgeS002G003082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G003082P07AtanArgument = q11EdgeS002G003082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G003082P07AtanArgument = N3.frac (199399267283044743403) (22947017278125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22947017278125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22947017278124999999 rfl
  have hInt5 : (0 : Int) * 22947017278125000000 ≤ (199399267283044743403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199399267283044743403 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G003082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G003082P07AtanMagnitude = N3.frac (199399267283044743403) (22947017278125000000) := rfl
  have hInt8 : (22947017278125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22947017278125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199399267283044743403 : Int) * 22947017278125000000 = (199399267283044743403 : Int) * 22947017278125000000 := rfl
  have hBridge11 : q11EdgeS002G003082P07AtanArgument = q11EdgeS002G003082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G003082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G003082P07AtanMagnitude = q11EdgeS002G003082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G003082P07AtanMagnitude = N3.frac (199399267283044743403) (22947017278125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22947017278125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22947017278124999999 rfl
  have hInt5 : (1 : Int) * 22947017278125000000 < (199399267283044743403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176452250004919743402 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G003082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (22947017278125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199399267283044743403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199399267283044743403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 22947017278125000000 * (199399267283044743403 : Int) = (22947017278125000000 : Int) * 1 * (199399267283044743403 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G003082P07AtanMagnitude) = N3.frac (22947017278125000000) (199399267283044743403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G003082P07AtanReduced = N3.frac (22947017278125000000) (199399267283044743403) := rfl
  have hInt14 : (199399267283044743403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (199399267283044743403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (22947017278125000000 : Int) * 199399267283044743403 = (22947017278125000000 : Int) * 199399267283044743403 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G003082P07AtanMagnitude) = q11EdgeS002G003082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G003082P07AtanIndex_exact : atIdx q11EdgeS002G003082P07AtanReduced = q11EdgeS002G003082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G003082P07AtanReduced = N3.frac (22947017278125000000) (199399267283044743403) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (199399267283044743403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199399267283044743402 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (22947017278125000000 : Int) * 8 < (1 : Int) * 199399267283044743403 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15823129058044743402 rfl
  have hBridge13 : q11EdgeS002G003082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G003082P07AtanIndex]
theorem q11EdgeS002G003082P07AtanRatio_exact : (q11EdgeS002G003082P07AtanReduced - (q11EdgeS002G003082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G003082P07AtanReduced * ((q11EdgeS002G003082P07AtanIndex : Rat) / 4)) = q11EdgeS002G003082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G003082P07AtanReduced = N3.frac (22947017278125000000) (199399267283044743403) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G003082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G003082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G003082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G003082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (199399267283044743403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (199399267283044743403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((22947017278125000000 : Int) * 1 - (0 : Int) * 199399267283044743403) * (199399267283044743403 : Int) = (22947017278125000000 : Int) * 199399267283044743403 * 1 := rfl
  have hBridge16 : (q11EdgeS002G003082P07AtanReduced - ((q11EdgeS002G003082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (22947017278125000000) (199399267283044743403) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (199399267283044743403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22947017278125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 199399267283044743403 * 1 := rfl
  have hBridge22 : (q11EdgeS002G003082P07AtanReduced * ((q11EdgeS002G003082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G003082P07AtanReduced * ((q11EdgeS002G003082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (199399267283044743403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (199399267283044743403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (22947017278125000000 : Int) * 1 * (199399267283044743403 : Int) = (22947017278125000000 : Int) * 199399267283044743403 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082P07AtanReduced - ((q11EdgeS002G003082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082P07AtanReduced * ((q11EdgeS002G003082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (22947017278125000000) (199399267283044743403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G003082P07AtanRatio = N3.frac (22947017278125000000) (199399267283044743403) := rfl
  have hInt35 : (199399267283044743403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (199399267283044743403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (22947017278125000000 : Int) * 199399267283044743403 = (22947017278125000000 : Int) * 199399267283044743403 := rfl
  have hBridge38 : ((q11EdgeS002G003082P07AtanReduced - ((q11EdgeS002G003082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082P07AtanReduced * ((q11EdgeS002G003082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G003082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G003082P07AtanDown_exact : rdn q11EdgeS002G003082P07AtanRatio = q11EdgeS002G003082P07AtanDown := by
  have hBridge1 : q11EdgeS002G003082P07AtanRatio = N3.frac (22947017278125000000) (199399267283044743403) := rfl
  have hInt2 : 0 < (199399267283044743403 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (126532623032 : Int) * 199399267283044743403 ≤ (22947017278125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92704304999032142104 rfl
  have hInt4 : (22947017278125000000 : Int) * 1099511627776 < ((126532623032 : Int)+1) * 199399267283044743403 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106694962284012601298 rfl
  have hBridge5 : (rdn q11EdgeS002G003082P07AtanRatio) = N3.frac (126532623032) 1099511627776 := root129_rdn_cert (126532623032 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082P07AtanDown = N3.frac (15816577879) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126532623032 : Int) * 137438953472 = (15816577879 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G003082P07AtanRatio) = q11EdgeS002G003082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G003082P07AtanUp_exact : rup q11EdgeS002G003082P07AtanRatio = q11EdgeS002G003082P07AtanUp := by
  have hBridge1 : q11EdgeS002G003082P07AtanRatio = N3.frac (22947017278125000000) (199399267283044743403) := rfl
  have hInt2 : 0 < (199399267283044743403 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((126532623033 : Int)-1) * 199399267283044743403 < (22947017278125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92704304999032142103 rfl
  have hInt4 : (22947017278125000000 : Int) * 1099511627776 ≤ (126532623033 : Int) * 199399267283044743403 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106694962284012601299 rfl
  have hBridge5 : (rup q11EdgeS002G003082P07AtanRatio) = N3.frac (126532623033) 1099511627776 := root129_rup_cert (126532623033 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082P07AtanUp = N3.frac (126532623033) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126532623033 : Int) * 1099511627776 = (126532623033 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G003082P07AtanRatio) = q11EdgeS002G003082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G003082P07AtanH0 : Rat := ((8296508153069775690944387158969606639511378803099799253338864806230945808195209511045478640998180023013733107509717 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS002G003082P07AtanH1 : Rat := ((145891005950772869061141612214371401397317338874221432354279430165479317976705921042831817723 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS002G003082P07AtanH2 : Rat := ((4627076487841653746681281876872741488895330635415721006194990462305077 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS002G003082P07AtanH3 : Rat := ((34964462113567609762482054281028017542088214559 : Rat) / (693 * 2 ^ 148))
def q11EdgeS002G003082P07AtanH4 : Rat := ((205532648024042140154855 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G003082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082P07AtanP1 : Rat := ((250164135802472138641 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G003082P07AtanP2 : Rat := ((62582094841797722493413214365060325326881 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G003082P07AtanP3 : Rat := ((15655795672806676580866072895617223675477919784976413476108721 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G003082P07AtanP4 : Rat := ((3916518594787765104760805919570235148422411553183635310276950738836193299501188161 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G003082P07AtanP5 : Rat := ((979772489619393818802253333890322784683948435977991279888828331659515468864595760194798437078219829201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G003082P07AtanP6 : Rat := ((245103938148672259031504371207799054218090778430175728254357366532732685818154457411393190242485871477999243875060212255841 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G003082P07AtanH6_exact : hsum (-q11EdgeS002G003082P07AtanDown ^ 2) 6 0 = q11EdgeS002G003082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G003082P07AtanDown = N3.frac (15816577879) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15816577879 : Int) * (15816577879 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (250164135802472138641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P07AtanDown ^ 2) = (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) := pow_two q11EdgeS002G003082P07AtanDown
  have hBridge8 : (q11EdgeS002G003082P07AtanDown ^ 2) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P07AtanDown ^ 2)) = N3.frac (-250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G003082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G003082P07AtanH5_exact : hsum (-q11EdgeS002G003082P07AtanDown ^ 2) 5 1 = q11EdgeS002G003082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G003082P07AtanDown = N3.frac (15816577879) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15816577879 : Int) * (15816577879 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (250164135802472138641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P07AtanDown ^ 2) = (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) := pow_two q11EdgeS002G003082P07AtanDown
  have hBridge8 : (q11EdgeS002G003082P07AtanDown ^ 2) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P07AtanDown ^ 2)) = N3.frac (-250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-250164135802472138641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P07AtanDown ^ 2)) * q11EdgeS002G003082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082P07AtanDown ^ 2)) * q11EdgeS002G003082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082P07AtanDown ^ 2)) * q11EdgeS002G003082P07AtanH6)) = q11EdgeS002G003082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P07AtanDown ^ 2) 5 0 q11EdgeS002G003082P07AtanH6 q11EdgeS002G003082P07AtanH5 q11EdgeS002G003082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b12ed3adc8ed9b10 : q11EdgeS002G003082P07AtanH4 = N3.frac (205532648024042140154855) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G003082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P07AtanH4_exact : hsum (-q11EdgeS002G003082P07AtanDown ^ 2) 4 2 = q11EdgeS002G003082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G003082P07AtanDown = N3.frac (15816577879) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15816577879 : Int) * (15816577879 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (250164135802472138641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P07AtanDown ^ 2) = (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) := pow_two q11EdgeS002G003082P07AtanDown
  have hBridge8 : (q11EdgeS002G003082P07AtanDown ^ 2) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P07AtanDown ^ 2)) = N3.frac (-250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P07AtanH4 = N3.frac (205532648024042140154855) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b12ed3adc8ed9b10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-250164135802472138641 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-250164135802472138641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P07AtanDown ^ 2)) * q11EdgeS002G003082P07AtanH5) = N3.frac (-250164135802472138641) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-250164135802472138641 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (205532648024042140154855 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082P07AtanDown ^ 2)) * q11EdgeS002G003082P07AtanH5)) = N3.frac (205532648024042140154855) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (205532648024042140154855 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (205532648024042140154855 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082P07AtanDown ^ 2)) * q11EdgeS002G003082P07AtanH5)) = q11EdgeS002G003082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P07AtanDown ^ 2) 4 1 q11EdgeS002G003082P07AtanH5 q11EdgeS002G003082P07AtanH4 q11EdgeS002G003082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_369bdc43f36ac39a : q11EdgeS002G003082P07AtanH3 = N3.frac (34964462113567609762482054281028017542088214559) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G003082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P07AtanH3_exact : hsum (-q11EdgeS002G003082P07AtanDown ^ 2) 3 3 = q11EdgeS002G003082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G003082P07AtanDown = N3.frac (15816577879) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15816577879 : Int) * (15816577879 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (250164135802472138641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P07AtanDown ^ 2) = (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) := pow_two q11EdgeS002G003082P07AtanDown
  have hBridge8 : (q11EdgeS002G003082P07AtanDown ^ 2) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P07AtanDown ^ 2)) = N3.frac (-250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P07AtanH3 = N3.frac (34964462113567609762482054281028017542088214559) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_369bdc43f36ac39a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P07AtanH4 = N3.frac (205532648024042140154855) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b12ed3adc8ed9b10
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-250164135802472138641 : Int) * (205532648024042140154855 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-51416897272128184815789066120998154769252055 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P07AtanDown ^ 2)) * q11EdgeS002G003082P07AtanH4) = N3.frac (-51416897272128184815789066120998154769252055) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-51416897272128184815789066120998154769252055 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (34964462113567609762482054281028017542088214559 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082P07AtanDown ^ 2)) * q11EdgeS002G003082P07AtanH4)) = N3.frac (34964462113567609762482054281028017542088214559) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (34964462113567609762482054281028017542088214559 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (34964462113567609762482054281028017542088214559 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082P07AtanDown ^ 2)) * q11EdgeS002G003082P07AtanH4)) = q11EdgeS002G003082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P07AtanDown ^ 2) 3 2 q11EdgeS002G003082P07AtanH4 q11EdgeS002G003082P07AtanH3 q11EdgeS002G003082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3556dcddac5a84c7 : q11EdgeS002G003082P07AtanH2 = N3.frac (4627076487841653746681281876872741488895330635415721006194990462305077) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G003082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P07AtanH2_exact : hsum (-q11EdgeS002G003082P07AtanDown ^ 2) 2 4 = q11EdgeS002G003082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G003082P07AtanDown = N3.frac (15816577879) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15816577879 : Int) * (15816577879 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (250164135802472138641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P07AtanDown ^ 2) = (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) := pow_two q11EdgeS002G003082P07AtanDown
  have hBridge8 : (q11EdgeS002G003082P07AtanDown ^ 2) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P07AtanDown ^ 2)) = N3.frac (-250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P07AtanH2 = N3.frac (4627076487841653746681281876872741488895330635415721006194990462305077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3556dcddac5a84c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P07AtanH3 = N3.frac (34964462113567609762482054281028017542088214559) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_369bdc43f36ac39a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-250164135802472138641 : Int) * (34964462113567609762482054281028017542088214559 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-8746854448438919548955697390681905062460927157886635231242002674319 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P07AtanDown ^ 2)) * q11EdgeS002G003082P07AtanH3) = N3.frac (-8746854448438919548955697390681905062460927157886635231242002674319) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-8746854448438919548955697390681905062460927157886635231242002674319 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4627076487841653746681281876872741488895330635415721006194990462305077 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082P07AtanDown ^ 2)) * q11EdgeS002G003082P07AtanH3)) = N3.frac (4627076487841653746681281876872741488895330635415721006194990462305077) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4627076487841653746681281876872741488895330635415721006194990462305077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4627076487841653746681281876872741488895330635415721006194990462305077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082P07AtanDown ^ 2)) * q11EdgeS002G003082P07AtanH3)) = q11EdgeS002G003082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P07AtanDown ^ 2) 2 3 q11EdgeS002G003082P07AtanH3 q11EdgeS002G003082P07AtanH2 q11EdgeS002G003082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e502fb71230b6b1e : q11EdgeS002G003082P07AtanH1 = N3.frac (145891005950772869061141612214371401397317338874221432354279430165479317976705921042831817723) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G003082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P07AtanH1_exact : hsum (-q11EdgeS002G003082P07AtanDown ^ 2) 1 5 = q11EdgeS002G003082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G003082P07AtanDown = N3.frac (15816577879) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15816577879 : Int) * (15816577879 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (250164135802472138641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P07AtanDown ^ 2) = (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) := pow_two q11EdgeS002G003082P07AtanDown
  have hBridge8 : (q11EdgeS002G003082P07AtanDown ^ 2) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P07AtanDown ^ 2)) = N3.frac (-250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P07AtanH1 = N3.frac (145891005950772869061141612214371401397317338874221432354279430165479317976705921042831817723) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e502fb71230b6b1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P07AtanH2 = N3.frac (4627076487841653746681281876872741488895330635415721006194990462305077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3556dcddac5a84c7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-250164135802472138641 : Int) * (4627076487841653746681281876872741488895330635415721006194990462305077 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-1157528590872845291361810917680584603585535793538340738516958522290082099959947434782180357 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P07AtanDown ^ 2)) * q11EdgeS002G003082P07AtanH2) = N3.frac (-1157528590872845291361810917680584603585535793538340738516958522290082099959947434782180357) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-1157528590872845291361810917680584603585535793538340738516958522290082099959947434782180357 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (145891005950772869061141612214371401397317338874221432354279430165479317976705921042831817723 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082P07AtanDown ^ 2)) * q11EdgeS002G003082P07AtanH2)) = N3.frac (145891005950772869061141612214371401397317338874221432354279430165479317976705921042831817723) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (145891005950772869061141612214371401397317338874221432354279430165479317976705921042831817723 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (145891005950772869061141612214371401397317338874221432354279430165479317976705921042831817723 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082P07AtanDown ^ 2)) * q11EdgeS002G003082P07AtanH2)) = q11EdgeS002G003082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P07AtanDown ^ 2) 1 4 q11EdgeS002G003082P07AtanH2 q11EdgeS002G003082P07AtanH1 q11EdgeS002G003082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_77e0acc06e6b061a : q11EdgeS002G003082P07AtanH0 = N3.frac (8296508153069775690944387158969606639511378803099799253338864806230945808195209511045478640998180023013733107509717) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G003082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P07AtanH0_exact : hsum (-q11EdgeS002G003082P07AtanDown ^ 2) 0 6 = q11EdgeS002G003082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G003082P07AtanDown = N3.frac (15816577879) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15816577879 : Int) * (15816577879 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (250164135802472138641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P07AtanDown ^ 2) = (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) := pow_two q11EdgeS002G003082P07AtanDown
  have hBridge8 : (q11EdgeS002G003082P07AtanDown ^ 2) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P07AtanDown ^ 2)) = N3.frac (-250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P07AtanH0 = N3.frac (8296508153069775690944387158969606639511378803099799253338864806230945808195209511045478640998180023013733107509717) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_77e0acc06e6b061a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P07AtanH1 = N3.frac (145891005950772869061141612214371401397317338874221432354279430165479317976705921042831817723) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e502fb71230b6b1e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-250164135802472138641 : Int) * (145891005950772869061141612214371401397317338874221432354279430165479317976705921042831817723 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-36496697425028414923952315334447427541922989634744979109916727320776966355439583714679597110720898336057296934443 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P07AtanDown ^ 2)) * q11EdgeS002G003082P07AtanH1) = N3.frac (-36496697425028414923952315334447427541922989634744979109916727320776966355439583714679597110720898336057296934443) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-36496697425028414923952315334447427541922989634744979109916727320776966355439583714679597110720898336057296934443 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8296508153069775690944387158969606639511378803099799253338864806230945808195209511045478640998180023013733107509717 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082P07AtanDown ^ 2)) * q11EdgeS002G003082P07AtanH1)) = N3.frac (8296508153069775690944387158969606639511378803099799253338864806230945808195209511045478640998180023013733107509717) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8296508153069775690944387158969606639511378803099799253338864806230945808195209511045478640998180023013733107509717 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8296508153069775690944387158969606639511378803099799253338864806230945808195209511045478640998180023013733107509717 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082P07AtanDown ^ 2)) * q11EdgeS002G003082P07AtanH1)) = q11EdgeS002G003082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P07AtanDown ^ 2) 0 5 q11EdgeS002G003082P07AtanH1 q11EdgeS002G003082P07AtanH0 q11EdgeS002G003082P07AtanH1_exact hBridge33
theorem q11EdgeS002G003082P07AtanP0_exact : (q11EdgeS002G003082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G003082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G003082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9b6b38d7d2995911 : q11EdgeS002G003082P07AtanP1 = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G003082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P07AtanP1_exact : (q11EdgeS002G003082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G003082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G003082P07AtanP1 = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9b6b38d7d2995911
  have hBridge2 : q11EdgeS002G003082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082P07AtanDown = N3.frac (15816577879) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15816577879 : Int) * (15816577879 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (250164135802472138641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P07AtanDown ^ 2) = (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) := pow_two q11EdgeS002G003082P07AtanDown
  have hBridge10 : (q11EdgeS002G003082P07AtanDown ^ 2) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (250164135802472138641 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (250164135802472138641 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P07AtanP0 * (q11EdgeS002G003082P07AtanDown ^ 2)) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (250164135802472138641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (250164135802472138641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P07AtanP0 * (q11EdgeS002G003082P07AtanDown ^ 2)) = q11EdgeS002G003082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P07AtanDown ^ 2) 0 q11EdgeS002G003082P07AtanP0 q11EdgeS002G003082P07AtanP1 q11EdgeS002G003082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_acb38509f7e8bca3 : q11EdgeS002G003082P07AtanP2 = N3.frac (62582094841797722493413214365060325326881) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G003082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P07AtanP2_exact : (q11EdgeS002G003082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G003082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G003082P07AtanP2 = N3.frac (62582094841797722493413214365060325326881) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_acb38509f7e8bca3
  have hBridge2 : q11EdgeS002G003082P07AtanP1 = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9b6b38d7d2995911
  have hBridge3 : q11EdgeS002G003082P07AtanDown = N3.frac (15816577879) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15816577879 : Int) * (15816577879 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (250164135802472138641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P07AtanDown ^ 2) = (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) := pow_two q11EdgeS002G003082P07AtanDown
  have hBridge10 : (q11EdgeS002G003082P07AtanDown ^ 2) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (250164135802472138641 : Int) * (250164135802472138641 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (62582094841797722493413214365060325326881 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P07AtanP1 * (q11EdgeS002G003082P07AtanDown ^ 2)) = N3.frac (62582094841797722493413214365060325326881) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62582094841797722493413214365060325326881 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (62582094841797722493413214365060325326881 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P07AtanP1 * (q11EdgeS002G003082P07AtanDown ^ 2)) = q11EdgeS002G003082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P07AtanDown ^ 2) 1 q11EdgeS002G003082P07AtanP1 q11EdgeS002G003082P07AtanP2 q11EdgeS002G003082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b1948d2ffe4e2d59 : q11EdgeS002G003082P07AtanP3 = N3.frac (15655795672806676580866072895617223675477919784976413476108721) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G003082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P07AtanP3_exact : (q11EdgeS002G003082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G003082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G003082P07AtanP3 = N3.frac (15655795672806676580866072895617223675477919784976413476108721) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b1948d2ffe4e2d59
  have hBridge2 : q11EdgeS002G003082P07AtanP2 = N3.frac (62582094841797722493413214365060325326881) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_acb38509f7e8bca3
  have hBridge3 : q11EdgeS002G003082P07AtanDown = N3.frac (15816577879) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15816577879 : Int) * (15816577879 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (250164135802472138641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P07AtanDown ^ 2) = (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) := pow_two q11EdgeS002G003082P07AtanDown
  have hBridge10 : (q11EdgeS002G003082P07AtanDown ^ 2) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62582094841797722493413214365060325326881 : Int) * (250164135802472138641 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (15655795672806676580866072895617223675477919784976413476108721 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P07AtanP2 * (q11EdgeS002G003082P07AtanDown ^ 2)) = N3.frac (15655795672806676580866072895617223675477919784976413476108721) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15655795672806676580866072895617223675477919784976413476108721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (15655795672806676580866072895617223675477919784976413476108721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P07AtanP2 * (q11EdgeS002G003082P07AtanDown ^ 2)) = q11EdgeS002G003082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P07AtanDown ^ 2) 2 q11EdgeS002G003082P07AtanP2 q11EdgeS002G003082P07AtanP3 q11EdgeS002G003082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b3203c743ff4271d : q11EdgeS002G003082P07AtanP4 = N3.frac (3916518594787765104760805919570235148422411553183635310276950738836193299501188161) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G003082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P07AtanP4_exact : (q11EdgeS002G003082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G003082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G003082P07AtanP4 = N3.frac (3916518594787765104760805919570235148422411553183635310276950738836193299501188161) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b3203c743ff4271d
  have hBridge2 : q11EdgeS002G003082P07AtanP3 = N3.frac (15655795672806676580866072895617223675477919784976413476108721) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b1948d2ffe4e2d59
  have hBridge3 : q11EdgeS002G003082P07AtanDown = N3.frac (15816577879) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15816577879 : Int) * (15816577879 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (250164135802472138641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P07AtanDown ^ 2) = (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) := pow_two q11EdgeS002G003082P07AtanDown
  have hBridge10 : (q11EdgeS002G003082P07AtanDown ^ 2) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15655795672806676580866072895617223675477919784976413476108721 : Int) * (250164135802472138641 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (3916518594787765104760805919570235148422411553183635310276950738836193299501188161 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P07AtanP3 * (q11EdgeS002G003082P07AtanDown ^ 2)) = N3.frac (3916518594787765104760805919570235148422411553183635310276950738836193299501188161) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3916518594787765104760805919570235148422411553183635310276950738836193299501188161 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (3916518594787765104760805919570235148422411553183635310276950738836193299501188161 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P07AtanP3 * (q11EdgeS002G003082P07AtanDown ^ 2)) = q11EdgeS002G003082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P07AtanDown ^ 2) 3 q11EdgeS002G003082P07AtanP3 q11EdgeS002G003082P07AtanP4 q11EdgeS002G003082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e9473f4be571d4cf : q11EdgeS002G003082P07AtanP5 = N3.frac (979772489619393818802253333890322784683948435977991279888828331659515468864595760194798437078219829201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G003082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P07AtanP5_exact : (q11EdgeS002G003082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G003082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G003082P07AtanP5 = N3.frac (979772489619393818802253333890322784683948435977991279888828331659515468864595760194798437078219829201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e9473f4be571d4cf
  have hBridge2 : q11EdgeS002G003082P07AtanP4 = N3.frac (3916518594787765104760805919570235148422411553183635310276950738836193299501188161) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b3203c743ff4271d
  have hBridge3 : q11EdgeS002G003082P07AtanDown = N3.frac (15816577879) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15816577879 : Int) * (15816577879 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (250164135802472138641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P07AtanDown ^ 2) = (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) := pow_two q11EdgeS002G003082P07AtanDown
  have hBridge10 : (q11EdgeS002G003082P07AtanDown ^ 2) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3916518594787765104760805919570235148422411553183635310276950738836193299501188161 : Int) * (250164135802472138641 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (979772489619393818802253333890322784683948435977991279888828331659515468864595760194798437078219829201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P07AtanP4 * (q11EdgeS002G003082P07AtanDown ^ 2)) = N3.frac (979772489619393818802253333890322784683948435977991279888828331659515468864595760194798437078219829201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (979772489619393818802253333890322784683948435977991279888828331659515468864595760194798437078219829201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (979772489619393818802253333890322784683948435977991279888828331659515468864595760194798437078219829201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P07AtanP4 * (q11EdgeS002G003082P07AtanDown ^ 2)) = q11EdgeS002G003082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P07AtanDown ^ 2) 4 q11EdgeS002G003082P07AtanP4 q11EdgeS002G003082P07AtanP5 q11EdgeS002G003082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_87ebb0cb22eda00b : q11EdgeS002G003082P07AtanP6 = N3.frac (245103938148672259031504371207799054218090778430175728254357366532732685818154457411393190242485871477999243875060212255841) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G003082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P07AtanP6_exact : (q11EdgeS002G003082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G003082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G003082P07AtanP6 = N3.frac (245103938148672259031504371207799054218090778430175728254357366532732685818154457411393190242485871477999243875060212255841) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_87ebb0cb22eda00b
  have hBridge2 : q11EdgeS002G003082P07AtanP5 = N3.frac (979772489619393818802253333890322784683948435977991279888828331659515468864595760194798437078219829201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e9473f4be571d4cf
  have hBridge3 : q11EdgeS002G003082P07AtanDown = N3.frac (15816577879) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15816577879 : Int) * (15816577879 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (250164135802472138641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P07AtanDown ^ 2) = (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanDown) := pow_two q11EdgeS002G003082P07AtanDown
  have hBridge10 : (q11EdgeS002G003082P07AtanDown ^ 2) = N3.frac (250164135802472138641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (979772489619393818802253333890322784683948435977991279888828331659515468864595760194798437078219829201 : Int) * (250164135802472138641 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (245103938148672259031504371207799054218090778430175728254357366532732685818154457411393190242485871477999243875060212255841 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P07AtanP5 * (q11EdgeS002G003082P07AtanDown ^ 2)) = N3.frac (245103938148672259031504371207799054218090778430175728254357366532732685818154457411393190242485871477999243875060212255841) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (245103938148672259031504371207799054218090778430175728254357366532732685818154457411393190242485871477999243875060212255841 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (245103938148672259031504371207799054218090778430175728254357366532732685818154457411393190242485871477999243875060212255841 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P07AtanP5 * (q11EdgeS002G003082P07AtanDown ^ 2)) = q11EdgeS002G003082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P07AtanDown ^ 2) 5 q11EdgeS002G003082P07AtanP5 q11EdgeS002G003082P07AtanP6 q11EdgeS002G003082P07AtanP5_exact hBridge19
def q11EdgeS002G003082P07AtanSeries : QI := ⟨((32223365681861503409124556614425315560901995593251701520018026235590085783730534671068346869583036687439782468988387812674178294900269993214157869521 : Rat) / (45045 * 2 ^ 481)), ((32223365682144153746670155138068872203275870771654747488322315098256627640459543455360007227597169236455655076927228334190044765932412351440151555631 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G003082P07AtanShifted : QI := ⟨((32223365681861503409124556614425315560901995593251701520018026235590085783730534671068346869583036687439782468988387812674178294900269993214157869521 : Rat) / (45045 * 2 ^ 481)), ((32223365682144153746670155138068872203275870771654747488322315098256627640459543455360007227597169236455655076927228334190044765932412351440151555631 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G003082P07AtanPositive : QI := ⟨((7811446479094046488906150770403696940760100129562122359046781396627608073667425320562407141829913920454561076294576496556199780183529523025178915886044113483325389 : Rat) / (859165191650390625 * 2 ^ 481)), ((7811446479099437616281787637128348188604790750948905534147656200094976735769810193699974834734681833750289082506120351840410185765114071431956263961047459127631923 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS002G003082P07AtanValue : QI := ⟨((1601130387733 : Rat) / 1099511627776), ((1601130387735 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f40088fb74890745 : q11EdgeS002G003082P07AtanSeries.lo = N3.frac (32223365681861503409124556614425315560901995593251701520018026235590085783730534671068346869583036687439782468988387812674178294900269993214157869521) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G003082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b8760106dead143 : q11EdgeS002G003082P07AtanSeries.hi = N3.frac (32223365682144153746670155138068872203275870771654747488322315098256627640459543455360007227597169236455655076927228334190044765932412351440151555631) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G003082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P07AtanSeries_exact : atser q11EdgeS002G003082P07AtanRatio = q11EdgeS002G003082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G003082P07AtanRatio q11EdgeS002G003082P07AtanDown q11EdgeS002G003082P07AtanUp q11EdgeS002G003082P07AtanH0 q11EdgeS002G003082P07AtanP6 q11EdgeS002G003082P07AtanSeries
    q11EdgeS002G003082P07AtanDown_exact q11EdgeS002G003082P07AtanUp_exact q11EdgeS002G003082P07AtanH0_exact q11EdgeS002G003082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P07AtanDown = N3.frac (15816577879) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G003082P07AtanUp = N3.frac (126532623033) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G003082P07AtanH0 = N3.frac (8296508153069775690944387158969606639511378803099799253338864806230945808195209511045478640998180023013733107509717) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_77e0acc06e6b061a
  have hBridge7 : q11EdgeS002G003082P07AtanP6 = N3.frac (245103938148672259031504371207799054218090778430175728254357366532732685818154457411393190242485871477999243875060212255841) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_87ebb0cb22eda00b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (15816577879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15816577879 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G003082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15816577879 : Int) * (8296508153069775690944387158969606639511378803099799253338864806230945808195209511045478640998180023013733107509717 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (131222367326786560136882934557770336807827201345897781499700205985203998835148127666172323636178796631258721981448118679750243 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanH0) = N3.frac (131222367326786560136882934557770336807827201345897781499700205985203998835148127666172323636178796631258721981448118679750243) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15816577879 : Int) * (245103938148672259031504371207799054218090778430175728254357366532732685818154457411393190242485871477999243875060212255841 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (3876705526178073865418650001737079033222976247732607769590584008862314727931678807698289135360540680788959875853003592958779449141239 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanP6) = N3.frac (3876705526178073865418650001737079033222976247732607769590584008862314727931678807698289135360540680788959875853003592958779449141239) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3876705526178073865418650001737079033222976247732607769590584008862314727931678807698289135360540680788959875853003592958779449141239 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (3876705526178073865418650001737079033222976247732607769590584008862314727931678807698289135360540680788959875853003592958779449141239 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanP6) / (13 : Rat)) = N3.frac (3876705526178073865418650001737079033222976247732607769590584008862314727931678807698289135360540680788959875853003592958779449141239) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((131222367326786560136882934557770336807827201345897781499700205985203998835148127666172323636178796631258721981448118679750243 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (3876705526178073865418650001737079033222976247732607769590584008862314727931678807698289135360540680788959875853003592958779449141239 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (32223365681861503409124556614425315560901995593251701520018026235590085783730534671068346869583036687439782468988387812674178294900269993214157869521 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanH0) - ((q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanP6) / (13 : Rat))) = N3.frac (32223365681861503409124556614425315560901995593251701520018026235590085783730534671068346869583036687439782468988387812674178294900269993214157869521) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((131222367326786560136882934557770336807827201345897781499700205985203998835148127666172323636178796631258721981448118679750243 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (3876705526178073865418650001737079033222976247732607769590584008862314727931678807698289135360540680788959875853003592958779449141239 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (32223365681888368978420970666312666805414033550951936745414813207433348530911950512132913403720385831147831015906255304613839609799474334796706655791 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanH0) + ((q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanP6) / (13 : Rat))) = N3.frac (32223365681888368978420970666312666805414033550951936745414813207433348530911950512132913403720385831147831015906255304613839609799474334796706655791) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((126532623033 : Int) * 137438953472 - (15816577879 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G003082P07AtanUp - q11EdgeS002G003082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((32223365681888368978420970666312666805414033550951936745414813207433348530911950512132913403720385831147831015906255304613839609799474334796706655791 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (32223365682144153746670155138068872203275870771654747488322315098256627640459543455360007227597169236455655076927228334190044765932412351440151555631 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanH0) + ((q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G003082P07AtanUp - q11EdgeS002G003082P07AtanDown)) = N3.frac (32223365682144153746670155138068872203275870771654747488322315098256627640459543455360007227597169236455655076927228334190044765932412351440151555631) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G003082P07AtanSeries.lo = N3.frac (32223365681861503409124556614425315560901995593251701520018026235590085783730534671068346869583036687439782468988387812674178294900269993214157869521) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f40088fb74890745
  have hBridge52 : q11EdgeS002G003082P07AtanSeries.hi = N3.frac (32223365682144153746670155138068872203275870771654747488322315098256627640459543455360007227597169236455655076927228334190044765932412351440151555631) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3b8760106dead143
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (32223365681861503409124556614425315560901995593251701520018026235590085783730534671068346869583036687439782468988387812674178294900269993214157869521 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (32223365681861503409124556614425315560901995593251701520018026235590085783730534671068346869583036687439782468988387812674178294900269993214157869521 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanH0) - ((q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanP6) / (13 : Rat))) = q11EdgeS002G003082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (32223365682144153746670155138068872203275870771654747488322315098256627640459543455360007227597169236455655076927228334190044765932412351440151555631 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (32223365682144153746670155138068872203275870771654747488322315098256627640459543455360007227597169236455655076927228334190044765932412351440151555631 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanH0) + ((q11EdgeS002G003082P07AtanDown * q11EdgeS002G003082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G003082P07AtanUp - q11EdgeS002G003082P07AtanDown)) = q11EdgeS002G003082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5f241d5b7ce1b6aa : q11EdgeS002G003082P07AtanShifted.lo = N3.frac (32223365681861503409124556614425315560901995593251701520018026235590085783730534671068346869583036687439782468988387812674178294900269993214157869521) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G003082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6ff583630a80cad : q11EdgeS002G003082P07AtanShifted.hi = N3.frac (32223365682144153746670155138068872203275870771654747488322315098256627640459543455360007227597169236455655076927228334190044765932412351440151555631) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G003082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P07AtanShifted_exact : atanS q11EdgeS002G003082P07AtanReduced = q11EdgeS002G003082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G003082P07AtanReduced q11EdgeS002G003082P07AtanRatio q11EdgeS002G003082P07AtanIndex q11EdgeS002G003082P07AtanSeries q11EdgeS002G003082P07AtanShifted
    q11EdgeS002G003082P07AtanIndex_exact q11EdgeS002G003082P07AtanRatio_exact q11EdgeS002G003082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P07AtanSeries.lo = N3.frac (32223365681861503409124556614425315560901995593251701520018026235590085783730534671068346869583036687439782468988387812674178294900269993214157869521) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f40088fb74890745
  have hBridge5 : q11EdgeS002G003082P07AtanSeries.hi = N3.frac (32223365682144153746670155138068872203275870771654747488322315098256627640459543455360007227597169236455655076927228334190044765932412351440151555631) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3b8760106dead143
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (32223365681861503409124556614425315560901995593251701520018026235590085783730534671068346869583036687439782468988387812674178294900269993214157869521 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (32223365681861503409124556614425315560901995593251701520018026235590085783730534671068346869583036687439782468988387812674178294900269993214157869521 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G003082P07AtanSeries.lo) = N3.frac (32223365681861503409124556614425315560901995593251701520018026235590085783730534671068346869583036687439782468988387812674178294900269993214157869521) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (32223365682144153746670155138068872203275870771654747488322315098256627640459543455360007227597169236455655076927228334190044765932412351440151555631 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (32223365682144153746670155138068872203275870771654747488322315098256627640459543455360007227597169236455655076927228334190044765932412351440151555631 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G003082P07AtanSeries.hi) = N3.frac (32223365682144153746670155138068872203275870771654747488322315098256627640459543455360007227597169236455655076927228334190044765932412351440151555631) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G003082P07AtanShifted.lo = N3.frac (32223365681861503409124556614425315560901995593251701520018026235590085783730534671068346869583036687439782468988387812674178294900269993214157869521) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5f241d5b7ce1b6aa
  have hBridge17 : q11EdgeS002G003082P07AtanShifted.hi = N3.frac (32223365682144153746670155138068872203275870771654747488322315098256627640459543455360007227597169236455655076927228334190044765932412351440151555631) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b6ff583630a80cad
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (32223365681861503409124556614425315560901995593251701520018026235590085783730534671068346869583036687439782468988387812674178294900269993214157869521 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (32223365681861503409124556614425315560901995593251701520018026235590085783730534671068346869583036687439782468988387812674178294900269993214157869521 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G003082P07AtanSeries.lo) = q11EdgeS002G003082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (32223365682144153746670155138068872203275870771654747488322315098256627640459543455360007227597169236455655076927228334190044765932412351440151555631 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (32223365682144153746670155138068872203275870771654747488322315098256627640459543455360007227597169236455655076927228334190044765932412351440151555631 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G003082P07AtanSeries.hi) = q11EdgeS002G003082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G003082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_aec1bbdcf182898e : q11EdgeS002G003082P07AtanPositive.lo = N3.frac (7811446479094046488906150770403696940760100129562122359046781396627608073667425320562407141829913920454561076294576496556199780183529523025178915886044113483325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G003082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_324a7ed70a6896db : q11EdgeS002G003082P07AtanPositive.hi = N3.frac (7811446479099437616281787637128348188604790750948905534147656200094976735769810193699974834734681833750289082506120351840410185765114071431956263961047459127631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G003082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P07AtanPositive_exact : atanP q11EdgeS002G003082P07AtanMagnitude = q11EdgeS002G003082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G003082P07AtanMagnitude q11EdgeS002G003082P07AtanReduced q11EdgeS002G003082P07AtanShifted q11EdgeS002G003082P07AtanPositive
    q11EdgeS002G003082P07AtanReduced_exact q11EdgeS002G003082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P07AtanMagnitude = N3.frac (199399267283044743403) (22947017278125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22947017278125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22947017278124999999 rfl
  have hInt7 : (1 : Int) * 22947017278125000000 < (199399267283044743403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176452250004919743402 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G003082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G003082P07AtanShifted.lo = N3.frac (32223365681861503409124556614425315560901995593251701520018026235590085783730534671068346869583036687439782468988387812674178294900269993214157869521) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5f241d5b7ce1b6aa
  have hBridge24 : q11EdgeS002G003082P07AtanShifted.hi = N3.frac (32223365682144153746670155138068872203275870771654747488322315098256627640459543455360007227597169236455655076927228334190044765932412351440151555631) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b6ff583630a80cad
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (32223365682144153746670155138068872203275870771654747488322315098256627640459543455360007227597169236455655076927228334190044765932412351440151555631 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7811446479094046488906150770403696940760100129562122359046781396627608073667425320562407141829913920454561076294576496556199780183529523025178915886044113483325389 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082P07AtanShifted.hi) = N3.frac (7811446479094046488906150770403696940760100129562122359046781396627608073667425320562407141829913920454561076294576496556199780183529523025178915886044113483325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (32223365681861503409124556614425315560901995593251701520018026235590085783730534671068346869583036687439782468988387812674178294900269993214157869521 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7811446479099437616281787637128348188604790750948905534147656200094976735769810193699974834734681833750289082506120351840410185765114071431956263961047459127631923 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082P07AtanShifted.lo) = N3.frac (7811446479099437616281787637128348188604790750948905534147656200094976735769810193699974834734681833750289082506120351840410185765114071431956263961047459127631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G003082P07AtanPositive.lo = N3.frac (7811446479094046488906150770403696940760100129562122359046781396627608073667425320562407141829913920454561076294576496556199780183529523025178915886044113483325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aec1bbdcf182898e
  have hBridge46 : q11EdgeS002G003082P07AtanPositive.hi = N3.frac (7811446479099437616281787637128348188604790750948905534147656200094976735769810193699974834734681833750289082506120351840410185765114071431956263961047459127631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_324a7ed70a6896db
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (7811446479094046488906150770403696940760100129562122359046781396627608073667425320562407141829913920454561076294576496556199780183529523025178915886044113483325389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7811446479094046488906150770403696940760100129562122359046781396627608073667425320562407141829913920454561076294576496556199780183529523025178915886044113483325389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082P07AtanShifted.hi) = q11EdgeS002G003082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (7811446479099437616281787637128348188604790750948905534147656200094976735769810193699974834734681833750289082506120351840410185765114071431956263961047459127631923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7811446479099437616281787637128348188604790750948905534147656200094976735769810193699974834734681833750289082506120351840410185765114071431956263961047459127631923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082P07AtanShifted.lo) = q11EdgeS002G003082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G003082P07AtanValue_exact : atanI q11EdgeS002G003082P07AtanArgument = q11EdgeS002G003082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G003082P07AtanArgument q11EdgeS002G003082P07AtanMagnitude q11EdgeS002G003082P07AtanPositive q11EdgeS002G003082P07AtanValue
    q11EdgeS002G003082P07AtanMagnitude_exact q11EdgeS002G003082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P07AtanArgument = N3.frac (199399267283044743403) (22947017278125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22947017278125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22947017278124999999 rfl
  have hInt7 : (0 : Int) * 22947017278125000000 ≤ (199399267283044743403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199399267283044743403 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G003082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082P07AtanPositive.lo = N3.frac (7811446479094046488906150770403696940760100129562122359046781396627608073667425320562407141829913920454561076294576496556199780183529523025178915886044113483325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aec1bbdcf182898e
  have hBridge10 : q11EdgeS002G003082P07AtanPositive.hi = N3.frac (7811446479099437616281787637128348188604790750948905534147656200094976735769810193699974834734681833750289082506120351840410185765114071431956263961047459127631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_324a7ed70a6896db
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1601130387733 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (7811446479094046488906150770403696940760100129562122359046781396627608073667425320562407141829913920454561076294576496556199780183529523025178915886044113483325389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2383701260513813652420958776997773173175217651646510873298951557995679493096831193097424845844367362973843592542159991184670602390681576773614137393967892858404864 rfl
  have hInt13 : (7811446479094046488906150770403696940760100129562122359046781396627608073667425320562407141829913920454561076294576496556199780183529523025178915886044113483325389 : Int) * 1099511627776 < ((1601130387733 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2980494122519323480703737848369703337538191899453023180139262753463856867649031476211015874236771089208712716675817964760361672407656009118942662606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS002G003082P07AtanPositive.lo) = N3.frac (1601130387733) 1099511627776 := root129_rdn_cert (1601130387733 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1601130387735 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (7811446479099437616281787637128348188604790750948905534147656200094976735769810193699974834734681833750289082506120351840410185765114071431956263961047459127631923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2947113113814922856393925255255693422564695448079464981851343814220657367477278926899238225043961887396910608876944187124821115697973363232526043411404597911093247 rfl
  have hInt17 : (7811446479099437616281787637128348188604790750948905534147656200094976735769810193699974834734681833750289082506120351840410185765114071431956263961047459127631923 : Int) * 1099511627776 ≤ (1601130387735 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2417082269218214276730771370111783088148714103020069071586870497238878993268583742409202495037176564785645700341033768820211159100364222660030756588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS002G003082P07AtanPositive.hi) = N3.frac (1601130387735) 1099511627776 := root129_rup_cert (1601130387735 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G003082P07AtanValue.lo = N3.frac (1601130387733) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G003082P07AtanValue.hi = N3.frac (1601130387735) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1601130387733 : Int) * 1099511627776 = (1601130387733 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G003082P07AtanPositive.lo) = q11EdgeS002G003082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1601130387735 : Int) * 1099511627776 = (1601130387735 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G003082P07AtanPositive.hi) = q11EdgeS002G003082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G003082P07 : EV := ⟨⟨((-819004225945 : Rat) / 1099511627776), ((-819004225941 : Rat) / 1099511627776)⟩, ⟨((541676199897 : Rat) / 2199023255552), ((135419049975 : Rat) / 549755813888)⟩, ⟨((1601130387733 : Rat) / 1099511627776), ((1601130387735 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G003082P07AtU_exact : edge q11EdgeS002G003082P07U q11EdgeS002G003082Y = q11EdgeS002G003082P07 := by
  refine q11Edge082_exact q11EdgeS002G003082P07U q11EdgeS002G003082Y q11EdgeS002G003082P07LogArgument q11EdgeS002G003082P07AtanArgument q11EdgeS002G003082P07LogValue q11EdgeS002G003082P07AtanValue q11EdgeS002G003082P07
    q11EdgeS002G003082P07LogArgument_exact q11EdgeS002G003082P07AtanArgument_exact q11EdgeS002G003082P07LogValue_exact q11EdgeS002G003082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P07U = N3.frac (199399267283044743403) (156892630737888375625) := rfl
  have hBridge5 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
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
  have hInt17 : 0 < (156892630737888375625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156892630737888375624 rfl
  have hInt18 : (0 : Int) * 156892630737888375625 ≤ (199399267283044743403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199399267283044743403 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G003082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251028209180621401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251028209180621400 rfl
  have hInt22 : (0 : Int) * 251028209180621401 ≤ (36715227645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36715227645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G003082P07LogValue.lo = N3.frac (541676199897) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G003082P07LogValue.hi = N3.frac (135419049975) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (541676199897 : Int) * (2199023255552 : Int) = (541676199897 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P07LogValue.lo) = N3.frac (541676199897) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (135419049975 : Int) * (549755813888 : Int) = (135419049975 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P07LogValue.hi) = N3.frac (135419049975) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G003082P07AtanValue.lo = N3.frac (1601130387733) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G003082P07AtanValue.hi = N3.frac (1601130387735) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((541676199897 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1657347055655 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1657347055655) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156892630737888375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (69002108723469815952172908544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (199399267283044743403 : Int) * (-1657347055655 : Int) * (69002108723469815952172908544000 : Int) = (-66094757706263715396517407018793 : Int) * 156892630737888375625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P07LogValue.lo) - (1 : Rat))) = N3.frac (-66094757706263715396517407018793) (69002108723469815952172908544000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36715227645000000 : Int) * (1601130387733 : Int) * (4312631795216863497010806784 : Int) = (918529166796003288731015625 : Int) * 251028209180621401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G003082Y * q11EdgeS002G003082P07AtanValue.lo) = N3.frac (918529166796003288731015625) (4312631795216863497010806784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (69002108723469815952172908544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (69002108723469815952172908544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-66094757706263715396517407018793 : Int) * 4312631795216863497010806784 + (918529166796003288731015625 : Int) * 69002108723469815952172908544000) * (69002108723469815952172908544000 : Int) = (-51398291037527662776821157018793 : Int) * 69002108723469815952172908544000 * 4312631795216863497010806784 := rfl
  have hBridge57 : ((q11EdgeS002G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P07AtanValue.lo)) = N3.frac (-51398291037527662776821157018793) (69002108723469815952172908544000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((135419049975 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-414336763913 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P07LogValue.hi) - (1 : Rat)) = N3.frac (-414336763913) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156892630737888375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86252635904337269940216135680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (199399267283044743403 : Int) * (-414336763913 : Int) * (86252635904337269940216135680000 : Int) = (-82618447132680094795184475215939 : Int) * 156892630737888375625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P07LogValue.hi) - (1 : Rat))) = N3.frac (-82618447132680094795184475215939) (86252635904337269940216135680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36715227645000000 : Int) * (1601130387735 : Int) * (4312631795216863497010806784 : Int) = (918529166797150639594921875 : Int) * 251028209180621401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G003082Y * q11EdgeS002G003082P07AtanValue.hi) = N3.frac (918529166797150639594921875) (4312631795216863497010806784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86252635904337269940216135680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86252635904337269940216135680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-82618447132680094795184475215939 : Int) * 4312631795216863497010806784 + (918529166797150639594921875 : Int) * 86252635904337269940216135680000) * (86252635904337269940216135680000 : Int) = (-64247863796737082003286037715939 : Int) * 86252635904337269940216135680000 * 4312631795216863497010806784 := rfl
  have hBridge77 : ((q11EdgeS002G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P07AtanValue.hi)) = N3.frac (-64247863796737082003286037715939) (86252635904337269940216135680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (69002108723469815952172908544000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-819004225945 : Int) * 69002108723469815952172908544000 ≤ (-51398291037527662776821157018793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61496266109551546309218121285632 rfl
  have hInt80 : (-51398291037527662776821157018793 : Int) * 1099511627776 < ((-819004225945 : Int)+1) * 69002108723469815952172908544000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7505842613918269642954787258367 rfl
  have hBridge81 : (rdn ((q11EdgeS002G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P07AtanValue.lo))) = N3.frac (-819004225945) 1099511627776 := root129_rdn_cert (-819004225945 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86252635904337269940216135680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-819004225941 : Int)-1) * 86252635904337269940216135680000 < (-64247863796737082003286037715939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7774296954794508791428820238335 rfl
  have hInt84 : (-64247863796737082003286037715939 : Int) * 1099511627776 ≤ (-819004225941 : Int) * 86252635904337269940216135680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78478338949542761148787315441664 rfl
  have hBridge85 : (rup ((q11EdgeS002G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P07AtanValue.hi))) = N3.frac (-819004225941) 1099511627776 := root129_rup_cert (-819004225941 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G003082P07.g.lo = N3.frac (-819004225945) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-819004225945 : Int) * 1099511627776 = (-819004225945 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P07AtanValue.lo))) = q11EdgeS002G003082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G003082P07.g.hi = N3.frac (-819004225941) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-819004225941 : Int) * 1099511627776 = (-819004225941 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P07AtanValue.hi))) = q11EdgeS002G003082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G003082P07.l.lo = N3.frac (541676199897) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (541676199897 : Int) * 2199023255552 = (541676199897 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P07LogValue.lo) = q11EdgeS002G003082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G003082P07.l.hi = N3.frac (135419049975) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (135419049975 : Int) * 549755813888 = (135419049975 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P07LogValue.hi) = q11EdgeS002G003082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G003082P07.a.lo = N3.frac (1601130387733) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1601130387733 : Int) * 1099511627776 = (1601130387733 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G003082P07AtanValue.lo = q11EdgeS002G003082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G003082P07.a.hi = N3.frac (1601130387735) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1601130387735 : Int) * 1099511627776 = (1601130387735 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G003082P07AtanValue.hi = q11EdgeS002G003082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G003082P07_exact : edge (q11EdgeS002G003082X - pinnedEdge 7) q11EdgeS002G003082Y = q11EdgeS002G003082P07 := by
  rw [q11EdgeS002G003082P07U_exact]
  exact q11EdgeS002G003082P07AtU_exact

end Li2Lean.P0.Q11Data
end
