/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G000.Coordinates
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
def q11EdgeS004G000082P00U : Rat := ((426126302077819161831 : Rat) / 212877805902500845000)
def q11EdgeS004G000082P00LogArgument : Rat := ((195090125709177723570522979872079367272561 : Rat) / 45316960245862823602998225225714025000000)
def q11EdgeS004G000082P00AtanArgument : Rat := ((426126302077819161831 : Rat) / 116217470230000000000)
theorem q11EdgeS004G000082P00U_exact : q11EdgeS004G000082X - pinnedEdge 0 = q11EdgeS004G000082P00U := by
  have hBridge1 : q11EdgeS004G000082X = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479345753553444373081 : Int) * 32 - (8 : Int) * 212877805902500845000) * (212877805902500845000 : Int) = (426126302077819161831 : Int) * 212877805902500845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G000082X - pinnedEdge 0) = N3.frac (426126302077819161831) (212877805902500845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G000082P00U = N3.frac (426126302077819161831) (212877805902500845000) := rfl
  have hInt9 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (426126302077819161831 : Int) * 212877805902500845000 = (426126302077819161831 : Int) * 212877805902500845000 := rfl
  have hBridge12 : (q11EdgeS004G000082X - pinnedEdge 0) = q11EdgeS004G000082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G000082P00LogArgument_exact : q11EdgeS004G000082P00U ^ 2 + q11EdgeS004G000082Y ^ 2 = q11EdgeS004G000082P00LogArgument := by
  have hBridge1 : q11EdgeS004G000082P00U = N3.frac (426126302077819161831) (212877805902500845000) := rfl
  have hInt2 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (426126302077819161831 : Int) * (426126302077819161831 : Int) * (45316960245862823602998225225714025000000 : Int) = (181583625322516787317622979872079367272561 : Int) * 212877805902500845000 * 212877805902500845000 := rfl
  have hBridge6 : (q11EdgeS004G000082P00U * q11EdgeS004G000082P00U) = N3.frac (181583625322516787317622979872079367272561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P00U ^ 2) = (q11EdgeS004G000082P00U * q11EdgeS004G000082P00U) := pow_two q11EdgeS004G000082P00U
  have hBridge8 : (q11EdgeS004G000082P00U ^ 2) = N3.frac (181583625322516787317622979872079367272561) (45316960245862823602998225225714025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt10 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23243494046000000 : Int) * (23243494046000000 : Int) * (1812678409834512944119929009028561 : Int) = (540260015466437450116000000000000 : Int) * 42575561180500169 * 42575561180500169 := rfl
  have hBridge14 : (q11EdgeS004G000082Y * q11EdgeS004G000082Y) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G000082Y ^ 2) = (q11EdgeS004G000082Y * q11EdgeS004G000082Y) := pow_two q11EdgeS004G000082Y
  have hBridge16 : (q11EdgeS004G000082Y ^ 2) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := hBridge15.trans hBridge14
  have hInt17 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((181583625322516787317622979872079367272561 : Int) * 1812678409834512944119929009028561 + (540260015466437450116000000000000 : Int) * 45316960245862823602998225225714025000000) * (45316960245862823602998225225714025000000 : Int) = (195090125709177723570522979872079367272561 : Int) * 45316960245862823602998225225714025000000 * 1812678409834512944119929009028561 := rfl
  have hBridge21 : ((q11EdgeS004G000082P00U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = N3.frac (195090125709177723570522979872079367272561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G000082P00LogArgument = N3.frac (195090125709177723570522979872079367272561) (45316960245862823602998225225714025000000) := rfl
  have hInt23 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (195090125709177723570522979872079367272561 : Int) * 45316960245862823602998225225714025000000 = (195090125709177723570522979872079367272561 : Int) * 45316960245862823602998225225714025000000 := rfl
  have hBridge26 : ((q11EdgeS004G000082P00U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = q11EdgeS004G000082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G000082P00AtanArgument_exact : q11EdgeS004G000082P00U / q11EdgeS004G000082Y = q11EdgeS004G000082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G000082P00U = N3.frac (426126302077819161831) (212877805902500845000) := rfl
  have hBridge2 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23243494046000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (426126302077819161831 : Int) * 42575561180500169 * (116217470230000000000 : Int) = (426126302077819161831 : Int) * 212877805902500845000 * (23243494046000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G000082P00U / q11EdgeS004G000082Y) = N3.frac (426126302077819161831) (116217470230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G000082P00AtanArgument = N3.frac (426126302077819161831) (116217470230000000000) := rfl
  have hInt10 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (426126302077819161831 : Int) * 116217470230000000000 = (426126302077819161831 : Int) * 116217470230000000000 := rfl
  have hBridge13 : (q11EdgeS004G000082P00U / q11EdgeS004G000082Y) = q11EdgeS004G000082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G000082P00LogK : Int := 2
def q11EdgeS004G000082P00LogDown : Rat := ((1183353100681 : Rat) / 1099511627776)
def q11EdgeS004G000082P00LogUp : Rat := ((591676550341 : Rat) / 549755813888)
def q11EdgeS004G000082P00LogY : Rat := ((83841472905 : Rat) / 2282864728457)
theorem q11EdgeS004G000082P00LogK_exact : logRed q11EdgeS004G000082P00LogArgument = q11EdgeS004G000082P00LogK := by
  have hBridge1 : q11EdgeS004G000082P00LogArgument = N3.frac (195090125709177723570522979872079367272561) (45316960245862823602998225225714025000000) := rfl
  have hInt2 : (45316960245862823602998225225714025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4861422826989424146089250607567310174959 : Int) * 195090125709177723570522979872079367272561 + (20928490907097365664600503411292918661262 : Int) * 45316960245862823602998225225714025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G000082P00LogArgument.num = (195090125709177723570522979872079367272561 : Int) ∧ q11EdgeS004G000082P00LogArgument.den = (45316960245862823602998225225714025000000 : Nat) := N3.canonical hInt2 (-4861422826989424146089250607567310174959) (20928490907097365664600503411292918661262) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 195090125709177723570522979872079367272561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (195090125709177723570522979872079367272561 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 195090125709177723570522979872079367272561 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45316960245862823602998225225714025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45316960245862823602998225225714025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45316960245862823602998225225714025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (181267840983451294411992900902856100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (195090125709177723570522979872079367272561 : Int) * 1 * (181267840983451294411992900902856100000000 : Int) = (195090125709177723570522979872079367272561 : Int) * 45316960245862823602998225225714025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G000082P00LogArgument / pow2z (2 : Int)) = N3.frac (195090125709177723570522979872079367272561) (181267840983451294411992900902856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (181267840983451294411992900902856100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181267840983451294411992900902856099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (195090125709177723570522979872079367272561 : Int) * 3 ≤ (4 : Int) * 181267840983451294411992900902856100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139800986806272006936402663995186298182317 rfl
  have hBridge42 : (q11EdgeS004G000082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (181267840983451294411992900902856100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181267840983451294411992900902856099999999 rfl
  have hInt45 : (2 : Int) * 181267840983451294411992900902856100000000 ≤ (195090125709177723570522979872079367272561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222734695160630581887583137810525901817683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G000082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 135 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G000082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G000082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 195090125709177723570522979872079367272561 : Int) - (Nat.log2 45316960245862823602998225225714025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G000082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G000082P00LogDown_exact : rdn (q11EdgeS004G000082P00LogArgument / pow2z q11EdgeS004G000082P00LogK) = q11EdgeS004G000082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G000082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G000082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P00LogArgument = N3.frac (195090125709177723570522979872079367272561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (181267840983451294411992900902856100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (195090125709177723570522979872079367272561 : Int) * 1 * (181267840983451294411992900902856100000000 : Int) = (195090125709177723570522979872079367272561 : Int) * 45316960245862823602998225225714025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P00LogArgument / pow2z q11EdgeS004G000082P00LogK) = N3.frac (195090125709177723570522979872079367272561) (181267840983451294411992900902856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (181267840983451294411992900902856100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1183353100681 : Int) * 181267840983451294411992900902856100000000 ≤ (195090125709177723570522979872079367272561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4927574329076374809339059962682470254336 rfl
  have hInt18 : (195090125709177723570522979872079367272561 : Int) * 1099511627776 < ((1183353100681 : Int)+1) * 181267840983451294411992900902856100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176340266654374919602653840940173629745663 rfl
  have hBridge19 : (rdn (q11EdgeS004G000082P00LogArgument / pow2z q11EdgeS004G000082P00LogK)) = N3.frac (1183353100681) 1099511627776 := root129_rdn_cert (1183353100681 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082P00LogDown = N3.frac (1183353100681) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1183353100681 : Int) * 1099511627776 = (1183353100681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G000082P00LogArgument / pow2z q11EdgeS004G000082P00LogK)) = q11EdgeS004G000082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082P00LogUp_exact : rup (q11EdgeS004G000082P00LogArgument / pow2z q11EdgeS004G000082P00LogK) = q11EdgeS004G000082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G000082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G000082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P00LogArgument = N3.frac (195090125709177723570522979872079367272561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (181267840983451294411992900902856100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (195090125709177723570522979872079367272561 : Int) * 1 * (181267840983451294411992900902856100000000 : Int) = (195090125709177723570522979872079367272561 : Int) * 45316960245862823602998225225714025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P00LogArgument / pow2z q11EdgeS004G000082P00LogK) = N3.frac (195090125709177723570522979872079367272561) (181267840983451294411992900902856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (181267840983451294411992900902856100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1183353100682 : Int)-1) * 181267840983451294411992900902856100000000 < (195090125709177723570522979872079367272561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4927574329076374809339059962682470254335 rfl
  have hInt18 : (195090125709177723570522979872079367272561 : Int) * 1099511627776 ≤ (1183353100682 : Int) * 181267840983451294411992900902856100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176340266654374919602653840940173629745664 rfl
  have hBridge19 : (rup (q11EdgeS004G000082P00LogArgument / pow2z q11EdgeS004G000082P00LogK)) = N3.frac (1183353100682) 1099511627776 := root129_rup_cert (1183353100682 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082P00LogUp = N3.frac (591676550341) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1183353100682 : Int) * 549755813888 = (591676550341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G000082P00LogArgument / pow2z q11EdgeS004G000082P00LogK)) = q11EdgeS004G000082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082P00LogY_exact : logCoordinate q11EdgeS004G000082P00LogDown = q11EdgeS004G000082P00LogY := by
  have hBridge1 : q11EdgeS004G000082P00LogDown = N3.frac (1183353100681) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1183353100681 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (83841472905 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G000082P00LogDown - (1 : Rat)) = N3.frac (83841472905) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1183353100681 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2282864728457 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G000082P00LogDown + (1 : Rat)) = N3.frac (2282864728457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83841472905 : Int) * 1099511627776 * (2282864728457 : Int) = (83841472905 : Int) * 1099511627776 * (2282864728457 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G000082P00LogDown - (1 : Rat)) / (q11EdgeS004G000082P00LogDown + (1 : Rat))) = N3.frac (83841472905) (2282864728457) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G000082P00LogDown = ((q11EdgeS004G000082P00LogDown - (1 : Rat)) / (q11EdgeS004G000082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G000082P00LogDown = N3.frac (83841472905) (2282864728457) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G000082P00LogY = N3.frac (83841472905) (2282864728457) := rfl
  have hInt23 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83841472905 : Int) * 2282864728457 = (83841472905 : Int) * 2282864728457 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G000082P00LogDown = q11EdgeS004G000082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G000082P00LogH0 : Rat := ((296133734319658237696333492271773233078396598084481179688861573398353561238678466950352957230901992146869053767036876180973148 : Rat) / 296000541637716635173465314823578582352230994299094621970127510665225732408978763928410165977953217698269060141256131632502173)
def q11EdgeS004G000082P00LogH1 : Rat := ((56843893884282289619991986323479817305872778323739923167776865238312254580678304689708189472610641197 : Rat) / 170393649342862615530919813352072097999959348777247756339691922051700401216891549873707878400378449831)
def q11EdgeS004G000082P00LogH2 : Rat := ((10909138420910103293303477078280737270026870796409096648816038132893886807648 : Rat) / 54493135526296786207868741730815623069092936575799802236124538363189172618865)
def q11EdgeS004G000082P00LogH3 : Rat := ((299067537708103237819042330909296958041674219881111 : Rat) / 2091276404447805284253826202999021109492697873101677)
def q11EdgeS004G000082P00LogH4 : Rat := ((57389449585973494443860564 : Rat) / 515935665474872182214484051)
def q11EdgeS004G000082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082P00LogP1 : Rat := ((7029392578879849139025 : Rat) / 5211471368433052345600849)
def q11EdgeS004G000082P00LogP2 : Rat := ((49412360028011096100018184820343033777950625 : Rat) / 27159433823997471224075664974013261162242829520801)
def q11EdgeS004G000082P00LogP3 : Rat := ((347338876885840493454951461827899120253751566000147600435210640625 : Rat) / 141540611756615029111347381119001618361280354742337148665258541203088760049)
def q11EdgeS004G000082P00LogP4 : Rat := ((2441581323537788729762010614503104580556892928377132944275254576341840078698424937890625 : Rat) / 737634845640097902731254603255723367965191986048691585886112216674027710895634415037696443291681601)
def q11EdgeS004G000082P00LogP5 : Rat := ((17162833636408172024895368500878795928847894000867419901469493519516411081672703286025517775007905505869140625 : Rat) / 3844162878411904352902146945760760809769233692196034051560097541106827693623100830239093064648743086990507274561767943279249)
def q11EdgeS004G000082P00LogP6 : Rat := ((120644295396317059408569774616230675421028315734503661714246811042988842412156383628551682709301484982802411870520801713222900390625 : Rat) / 20033744776436828596872092990831750546942043442048629433906019107215681567077144835878983774296530248106665573099279186923745952638701476240298482401)
theorem q11EdgeS004G000082P00LogH6_exact : hsum (q11EdgeS004G000082P00LogY ^ 2) 6 0 = q11EdgeS004G000082P00LogH6 := by
  have hBridge1 : q11EdgeS004G000082P00LogY = N3.frac (83841472905) (2282864728457) := rfl
  have hInt2 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83841472905 : Int) * (83841472905 : Int) * (5211471368433052345600849 : Int) = (7029392578879849139025 : Int) * 2282864728457 * 2282864728457 := rfl
  have hBridge6 : (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) = N3.frac (7029392578879849139025) (5211471368433052345600849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P00LogY ^ 2) = (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) := pow_two q11EdgeS004G000082P00LogY
  have hBridge8 : (q11EdgeS004G000082P00LogY ^ 2) = N3.frac (7029392578879849139025) (5211471368433052345600849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G000082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G000082P00LogH5_exact : hsum (q11EdgeS004G000082P00LogY ^ 2) 5 1 = q11EdgeS004G000082P00LogH5 := by
  have hBridge1 : q11EdgeS004G000082P00LogY = N3.frac (83841472905) (2282864728457) := rfl
  have hInt2 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83841472905 : Int) * (83841472905 : Int) * (5211471368433052345600849 : Int) = (7029392578879849139025 : Int) * 2282864728457 * 2282864728457 := rfl
  have hBridge6 : (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) = N3.frac (7029392578879849139025) (5211471368433052345600849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P00LogY ^ 2) = (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) := pow_two q11EdgeS004G000082P00LogY
  have hBridge8 : (q11EdgeS004G000082P00LogY ^ 2) = N3.frac (7029392578879849139025) (5211471368433052345600849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7029392578879849139025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5211471368433052345600849 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G000082P00LogY ^ 2) * q11EdgeS004G000082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082P00LogY ^ 2) * q11EdgeS004G000082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082P00LogY ^ 2) * q11EdgeS004G000082P00LogH6)) = q11EdgeS004G000082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P00LogY ^ 2) 5 0 q11EdgeS004G000082P00LogH6 q11EdgeS004G000082P00LogH5 q11EdgeS004G000082P00LogH6_exact hBridge32
theorem q11EdgeS004G000082P00LogH4_exact : hsum (q11EdgeS004G000082P00LogY ^ 2) 4 2 = q11EdgeS004G000082P00LogH4 := by
  have hBridge1 : q11EdgeS004G000082P00LogY = N3.frac (83841472905) (2282864728457) := rfl
  have hInt2 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83841472905 : Int) * (83841472905 : Int) * (5211471368433052345600849 : Int) = (7029392578879849139025 : Int) * 2282864728457 * 2282864728457 := rfl
  have hBridge6 : (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) = N3.frac (7029392578879849139025) (5211471368433052345600849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P00LogY ^ 2) = (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) := pow_two q11EdgeS004G000082P00LogY
  have hBridge8 : (q11EdgeS004G000082P00LogY ^ 2) = N3.frac (7029392578879849139025) (5211471368433052345600849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P00LogH4 = N3.frac (57389449585973494443860564) (515935665474872182214484051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57326185052763575801609339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7029392578879849139025 : Int) * (1 : Int) * (57326185052763575801609339 : Int) = (7029392578879849139025 : Int) * 5211471368433052345600849 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G000082P00LogY ^ 2) * q11EdgeS004G000082P00LogH5) = N3.frac (7029392578879849139025) (57326185052763575801609339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57326185052763575801609339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (515935665474872182214484051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57326185052763575801609339 + (7029392578879849139025 : Int) * 9) * (515935665474872182214484051 : Int) = (57389449585973494443860564 : Int) * 9 * 57326185052763575801609339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082P00LogY ^ 2) * q11EdgeS004G000082P00LogH5)) = N3.frac (57389449585973494443860564) (515935665474872182214484051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (515935665474872182214484051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (515935665474872182214484051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57389449585973494443860564 : Int) * 515935665474872182214484051 = (57389449585973494443860564 : Int) * 515935665474872182214484051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082P00LogY ^ 2) * q11EdgeS004G000082P00LogH5)) = q11EdgeS004G000082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P00LogY ^ 2) 4 1 q11EdgeS004G000082P00LogH5 q11EdgeS004G000082P00LogH4 q11EdgeS004G000082P00LogH5_exact hBridge32
theorem q11EdgeS004G000082P00LogH3_exact : hsum (q11EdgeS004G000082P00LogY ^ 2) 3 3 = q11EdgeS004G000082P00LogH3 := by
  have hBridge1 : q11EdgeS004G000082P00LogY = N3.frac (83841472905) (2282864728457) := rfl
  have hInt2 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83841472905 : Int) * (83841472905 : Int) * (5211471368433052345600849 : Int) = (7029392578879849139025 : Int) * 2282864728457 * 2282864728457 := rfl
  have hBridge6 : (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) = N3.frac (7029392578879849139025) (5211471368433052345600849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P00LogY ^ 2) = (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) := pow_two q11EdgeS004G000082P00LogY
  have hBridge8 : (q11EdgeS004G000082P00LogY ^ 2) = N3.frac (7029392578879849139025) (5211471368433052345600849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P00LogH3 = N3.frac (299067537708103237819042330909296958041674219881111) (2091276404447805284253826202999021109492697873101677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P00LogH4 = N3.frac (57389449585973494443860564) (515935665474872182214484051) := rfl
  have hInt19 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (515935665474872182214484051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (298753772063972183464832314714145872784671124728811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7029392578879849139025 : Int) * (57389449585973494443860564 : Int) * (298753772063972183464832314714145872784671124728811 : Int) = (44823663447293479172859456450155036714727878900 : Int) * 5211471368433052345600849 * 515935665474872182214484051 := rfl
  have hBridge23 : ((q11EdgeS004G000082P00LogY ^ 2) * q11EdgeS004G000082P00LogH4) = N3.frac (44823663447293479172859456450155036714727878900) (298753772063972183464832314714145872784671124728811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (298753772063972183464832314714145872784671124728811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2091276404447805284253826202999021109492697873101677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 298753772063972183464832314714145872784671124728811 + (44823663447293479172859456450155036714727878900 : Int) * 7) * (2091276404447805284253826202999021109492697873101677 : Int) = (299067537708103237819042330909296958041674219881111 : Int) * 7 * 298753772063972183464832314714145872784671124728811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082P00LogY ^ 2) * q11EdgeS004G000082P00LogH4)) = N3.frac (299067537708103237819042330909296958041674219881111) (2091276404447805284253826202999021109492697873101677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2091276404447805284253826202999021109492697873101677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2091276404447805284253826202999021109492697873101677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (299067537708103237819042330909296958041674219881111 : Int) * 2091276404447805284253826202999021109492697873101677 = (299067537708103237819042330909296958041674219881111 : Int) * 2091276404447805284253826202999021109492697873101677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082P00LogY ^ 2) * q11EdgeS004G000082P00LogH4)) = q11EdgeS004G000082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P00LogY ^ 2) 3 2 q11EdgeS004G000082P00LogH4 q11EdgeS004G000082P00LogH3 q11EdgeS004G000082P00LogH4_exact hBridge32
theorem q11EdgeS004G000082P00LogH2_exact : hsum (q11EdgeS004G000082P00LogY ^ 2) 2 4 = q11EdgeS004G000082P00LogH2 := by
  have hBridge1 : q11EdgeS004G000082P00LogY = N3.frac (83841472905) (2282864728457) := rfl
  have hInt2 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83841472905 : Int) * (83841472905 : Int) * (5211471368433052345600849 : Int) = (7029392578879849139025 : Int) * 2282864728457 * 2282864728457 := rfl
  have hBridge6 : (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) = N3.frac (7029392578879849139025) (5211471368433052345600849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P00LogY ^ 2) = (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) := pow_two q11EdgeS004G000082P00LogY
  have hBridge8 : (q11EdgeS004G000082P00LogY ^ 2) = N3.frac (7029392578879849139025) (5211471368433052345600849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P00LogH2 = N3.frac (10909138420910103293303477078280737270026870796409096648816038132893886807648) (54493135526296786207868741730815623069092936575799802236124538363189172618865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P00LogH3 = N3.frac (299067537708103237819042330909296958041674219881111) (2091276404447805284253826202999021109492697873101677) := rfl
  have hInt19 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2091276404447805284253826202999021109492697873101677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10898627105259357241573748346163124613818587315159960447224907672637834523773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7029392578879849139025 : Int) * (299067537708103237819042330909296958041674219881111 : Int) * (10898627105259357241573748346163124613818587315159960447224907672637834523773 : Int) = (2102263130149210345945746423522531241656696249827240318226092051210456775 : Int) * 5211471368433052345600849 * 2091276404447805284253826202999021109492697873101677 := rfl
  have hBridge23 : ((q11EdgeS004G000082P00LogY ^ 2) * q11EdgeS004G000082P00LogH3) = N3.frac (2102263130149210345945746423522531241656696249827240318226092051210456775) (10898627105259357241573748346163124613818587315159960447224907672637834523773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10898627105259357241573748346163124613818587315159960447224907672637834523773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54493135526296786207868741730815623069092936575799802236124538363189172618865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10898627105259357241573748346163124613818587315159960447224907672637834523773 + (2102263130149210345945746423522531241656696249827240318226092051210456775 : Int) * 5) * (54493135526296786207868741730815623069092936575799802236124538363189172618865 : Int) = (10909138420910103293303477078280737270026870796409096648816038132893886807648 : Int) * 5 * 10898627105259357241573748346163124613818587315159960447224907672637834523773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082P00LogY ^ 2) * q11EdgeS004G000082P00LogH3)) = N3.frac (10909138420910103293303477078280737270026870796409096648816038132893886807648) (54493135526296786207868741730815623069092936575799802236124538363189172618865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54493135526296786207868741730815623069092936575799802236124538363189172618865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54493135526296786207868741730815623069092936575799802236124538363189172618865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10909138420910103293303477078280737270026870796409096648816038132893886807648 : Int) * 54493135526296786207868741730815623069092936575799802236124538363189172618865 = (10909138420910103293303477078280737270026870796409096648816038132893886807648 : Int) * 54493135526296786207868741730815623069092936575799802236124538363189172618865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082P00LogY ^ 2) * q11EdgeS004G000082P00LogH3)) = q11EdgeS004G000082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P00LogY ^ 2) 2 3 q11EdgeS004G000082P00LogH3 q11EdgeS004G000082P00LogH2 q11EdgeS004G000082P00LogH3_exact hBridge32
theorem q11EdgeS004G000082P00LogH1_exact : hsum (q11EdgeS004G000082P00LogY ^ 2) 1 5 = q11EdgeS004G000082P00LogH1 := by
  have hBridge1 : q11EdgeS004G000082P00LogY = N3.frac (83841472905) (2282864728457) := rfl
  have hInt2 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83841472905 : Int) * (83841472905 : Int) * (5211471368433052345600849 : Int) = (7029392578879849139025 : Int) * 2282864728457 * 2282864728457 := rfl
  have hBridge6 : (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) = N3.frac (7029392578879849139025) (5211471368433052345600849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P00LogY ^ 2) = (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) := pow_two q11EdgeS004G000082P00LogY
  have hBridge8 : (q11EdgeS004G000082P00LogY ^ 2) = N3.frac (7029392578879849139025) (5211471368433052345600849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P00LogH1 = N3.frac (56843893884282289619991986323479817305872778323739923167776865238312254580678304689708189472610641197) (170393649342862615530919813352072097999959348777247756339691922051700401216891549873707878400378449831) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P00LogH2 = N3.frac (10909138420910103293303477078280737270026870796409096648816038132893886807648) (54493135526296786207868741730815623069092936575799802236124538363189172618865) := rfl
  have hInt19 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54493135526296786207868741730815623069092936575799802236124538363189172618865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56797883114287538510306604450690699333319782925749252113230640683900133738963849957902626133459483277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7029392578879849139025 : Int) * (10909138420910103293303477078280737270026870796409096648816038132893886807648 : Int) * (56797883114287538510306604450690699333319782925749252113230640683900133738963849957902626133459483277 : Int) = (15336923331583703228460624263039324184331799330223684848741518137373613904818243935187779717052640 : Int) * 5211471368433052345600849 * 54493135526296786207868741730815623069092936575799802236124538363189172618865 := rfl
  have hBridge23 : ((q11EdgeS004G000082P00LogY ^ 2) * q11EdgeS004G000082P00LogH2) = N3.frac (15336923331583703228460624263039324184331799330223684848741518137373613904818243935187779717052640) (56797883114287538510306604450690699333319782925749252113230640683900133738963849957902626133459483277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56797883114287538510306604450690699333319782925749252113230640683900133738963849957902626133459483277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (170393649342862615530919813352072097999959348777247756339691922051700401216891549873707878400378449831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56797883114287538510306604450690699333319782925749252113230640683900133738963849957902626133459483277 + (15336923331583703228460624263039324184331799330223684848741518137373613904818243935187779717052640 : Int) * 3) * (170393649342862615530919813352072097999959348777247756339691922051700401216891549873707878400378449831 : Int) = (56843893884282289619991986323479817305872778323739923167776865238312254580678304689708189472610641197 : Int) * 3 * 56797883114287538510306604450690699333319782925749252113230640683900133738963849957902626133459483277 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082P00LogY ^ 2) * q11EdgeS004G000082P00LogH2)) = N3.frac (56843893884282289619991986323479817305872778323739923167776865238312254580678304689708189472610641197) (170393649342862615530919813352072097999959348777247756339691922051700401216891549873707878400378449831) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (170393649342862615530919813352072097999959348777247756339691922051700401216891549873707878400378449831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170393649342862615530919813352072097999959348777247756339691922051700401216891549873707878400378449831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56843893884282289619991986323479817305872778323739923167776865238312254580678304689708189472610641197 : Int) * 170393649342862615530919813352072097999959348777247756339691922051700401216891549873707878400378449831 = (56843893884282289619991986323479817305872778323739923167776865238312254580678304689708189472610641197 : Int) * 170393649342862615530919813352072097999959348777247756339691922051700401216891549873707878400378449831 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082P00LogY ^ 2) * q11EdgeS004G000082P00LogH2)) = q11EdgeS004G000082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P00LogY ^ 2) 1 4 q11EdgeS004G000082P00LogH2 q11EdgeS004G000082P00LogH1 q11EdgeS004G000082P00LogH2_exact hBridge32
theorem q11EdgeS004G000082P00LogH0_exact : hsum (q11EdgeS004G000082P00LogY ^ 2) 0 6 = q11EdgeS004G000082P00LogH0 := by
  have hBridge1 : q11EdgeS004G000082P00LogY = N3.frac (83841472905) (2282864728457) := rfl
  have hInt2 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83841472905 : Int) * (83841472905 : Int) * (5211471368433052345600849 : Int) = (7029392578879849139025 : Int) * 2282864728457 * 2282864728457 := rfl
  have hBridge6 : (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) = N3.frac (7029392578879849139025) (5211471368433052345600849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P00LogY ^ 2) = (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) := pow_two q11EdgeS004G000082P00LogY
  have hBridge8 : (q11EdgeS004G000082P00LogY ^ 2) = N3.frac (7029392578879849139025) (5211471368433052345600849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P00LogH0 = N3.frac (296133734319658237696333492271773233078396598084481179688861573398353561238678466950352957230901992146869053767036876180973148) (296000541637716635173465314823578582352230994299094621970127510665225732408978763928410165977953217698269060141256131632502173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P00LogH1 = N3.frac (56843893884282289619991986323479817305872778323739923167776865238312254580678304689708189472610641197) (170393649342862615530919813352072097999959348777247756339691922051700401216891549873707878400378449831) := rfl
  have hInt19 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170393649342862615530919813352072097999959348777247756339691922051700401216891549873707878400378449831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296000541637716635173465314823578582352230994299094621970127510665225732408978763928410165977953217698269060141256131632502173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7029392578879849139025 : Int) * (56843893884282289619991986323479817305872778323739923167776865238312254580678304689708189472610641197 : Int) * (296000541637716635173465314823578582352230994299094621970127510665225732408978763928410165977953217698269060141256131632502173 : Int) = (133192681941602522868177448194650726165603785386557718734062733127828829699703021942791252948774448599993625780744548470975 : Int) * 5211471368433052345600849 * 170393649342862615530919813352072097999959348777247756339691922051700401216891549873707878400378449831 := rfl
  have hBridge23 : ((q11EdgeS004G000082P00LogY ^ 2) * q11EdgeS004G000082P00LogH1) = N3.frac (133192681941602522868177448194650726165603785386557718734062733127828829699703021942791252948774448599993625780744548470975) (296000541637716635173465314823578582352230994299094621970127510665225732408978763928410165977953217698269060141256131632502173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (296000541637716635173465314823578582352230994299094621970127510665225732408978763928410165977953217698269060141256131632502173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (296000541637716635173465314823578582352230994299094621970127510665225732408978763928410165977953217698269060141256131632502173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 296000541637716635173465314823578582352230994299094621970127510665225732408978763928410165977953217698269060141256131632502173 + (133192681941602522868177448194650726165603785386557718734062733127828829699703021942791252948774448599993625780744548470975 : Int) * 1) * (296000541637716635173465314823578582352230994299094621970127510665225732408978763928410165977953217698269060141256131632502173 : Int) = (296133734319658237696333492271773233078396598084481179688861573398353561238678466950352957230901992146869053767036876180973148 : Int) * 1 * 296000541637716635173465314823578582352230994299094621970127510665225732408978763928410165977953217698269060141256131632502173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082P00LogY ^ 2) * q11EdgeS004G000082P00LogH1)) = N3.frac (296133734319658237696333492271773233078396598084481179688861573398353561238678466950352957230901992146869053767036876180973148) (296000541637716635173465314823578582352230994299094621970127510665225732408978763928410165977953217698269060141256131632502173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (296000541637716635173465314823578582352230994299094621970127510665225732408978763928410165977953217698269060141256131632502173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (296000541637716635173465314823578582352230994299094621970127510665225732408978763928410165977953217698269060141256131632502173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (296133734319658237696333492271773233078396598084481179688861573398353561238678466950352957230901992146869053767036876180973148 : Int) * 296000541637716635173465314823578582352230994299094621970127510665225732408978763928410165977953217698269060141256131632502173 = (296133734319658237696333492271773233078396598084481179688861573398353561238678466950352957230901992146869053767036876180973148 : Int) * 296000541637716635173465314823578582352230994299094621970127510665225732408978763928410165977953217698269060141256131632502173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082P00LogY ^ 2) * q11EdgeS004G000082P00LogH1)) = q11EdgeS004G000082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P00LogY ^ 2) 0 5 q11EdgeS004G000082P00LogH1 q11EdgeS004G000082P00LogH0 q11EdgeS004G000082P00LogH1_exact hBridge32
theorem q11EdgeS004G000082P00LogP0_exact : (q11EdgeS004G000082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G000082P00LogP0 := by
  have hBridge1 : q11EdgeS004G000082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G000082P00LogP1_exact : (q11EdgeS004G000082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G000082P00LogP1 := by
  have hBridge1 : q11EdgeS004G000082P00LogP1 = N3.frac (7029392578879849139025) (5211471368433052345600849) := rfl
  have hBridge2 : q11EdgeS004G000082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082P00LogY = N3.frac (83841472905) (2282864728457) := rfl
  have hInt4 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83841472905 : Int) * (83841472905 : Int) * (5211471368433052345600849 : Int) = (7029392578879849139025 : Int) * 2282864728457 * 2282864728457 := rfl
  have hBridge8 : (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) = N3.frac (7029392578879849139025) (5211471368433052345600849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P00LogY ^ 2) = (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) := pow_two q11EdgeS004G000082P00LogY
  have hBridge10 : (q11EdgeS004G000082P00LogY ^ 2) = N3.frac (7029392578879849139025) (5211471368433052345600849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7029392578879849139025 : Int) * (5211471368433052345600849 : Int) = (7029392578879849139025 : Int) * 1 * 5211471368433052345600849 := rfl
  have hBridge15 : (q11EdgeS004G000082P00LogP0 * (q11EdgeS004G000082P00LogY ^ 2)) = N3.frac (7029392578879849139025) (5211471368433052345600849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7029392578879849139025 : Int) * 5211471368433052345600849 = (7029392578879849139025 : Int) * 5211471368433052345600849 := rfl
  have hBridge19 : (q11EdgeS004G000082P00LogP0 * (q11EdgeS004G000082P00LogY ^ 2)) = q11EdgeS004G000082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P00LogY ^ 2) 0 q11EdgeS004G000082P00LogP0 q11EdgeS004G000082P00LogP1 q11EdgeS004G000082P00LogP0_exact hBridge19
theorem q11EdgeS004G000082P00LogP2_exact : (q11EdgeS004G000082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G000082P00LogP2 := by
  have hBridge1 : q11EdgeS004G000082P00LogP2 = N3.frac (49412360028011096100018184820343033777950625) (27159433823997471224075664974013261162242829520801) := rfl
  have hBridge2 : q11EdgeS004G000082P00LogP1 = N3.frac (7029392578879849139025) (5211471368433052345600849) := rfl
  have hBridge3 : q11EdgeS004G000082P00LogY = N3.frac (83841472905) (2282864728457) := rfl
  have hInt4 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83841472905 : Int) * (83841472905 : Int) * (5211471368433052345600849 : Int) = (7029392578879849139025 : Int) * 2282864728457 * 2282864728457 := rfl
  have hBridge8 : (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) = N3.frac (7029392578879849139025) (5211471368433052345600849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P00LogY ^ 2) = (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) := pow_two q11EdgeS004G000082P00LogY
  have hBridge10 : (q11EdgeS004G000082P00LogY ^ 2) = N3.frac (7029392578879849139025) (5211471368433052345600849) := hBridge9.trans hBridge8
  have hInt11 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27159433823997471224075664974013261162242829520801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7029392578879849139025 : Int) * (7029392578879849139025 : Int) * (27159433823997471224075664974013261162242829520801 : Int) = (49412360028011096100018184820343033777950625 : Int) * 5211471368433052345600849 * 5211471368433052345600849 := rfl
  have hBridge15 : (q11EdgeS004G000082P00LogP1 * (q11EdgeS004G000082P00LogY ^ 2)) = N3.frac (49412360028011096100018184820343033777950625) (27159433823997471224075664974013261162242829520801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27159433823997471224075664974013261162242829520801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27159433823997471224075664974013261162242829520801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49412360028011096100018184820343033777950625 : Int) * 27159433823997471224075664974013261162242829520801 = (49412360028011096100018184820343033777950625 : Int) * 27159433823997471224075664974013261162242829520801 := rfl
  have hBridge19 : (q11EdgeS004G000082P00LogP1 * (q11EdgeS004G000082P00LogY ^ 2)) = q11EdgeS004G000082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P00LogY ^ 2) 1 q11EdgeS004G000082P00LogP1 q11EdgeS004G000082P00LogP2 q11EdgeS004G000082P00LogP1_exact hBridge19
theorem q11EdgeS004G000082P00LogP3_exact : (q11EdgeS004G000082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G000082P00LogP3 := by
  have hBridge1 : q11EdgeS004G000082P00LogP3 = N3.frac (347338876885840493454951461827899120253751566000147600435210640625) (141540611756615029111347381119001618361280354742337148665258541203088760049) := rfl
  have hBridge2 : q11EdgeS004G000082P00LogP2 = N3.frac (49412360028011096100018184820343033777950625) (27159433823997471224075664974013261162242829520801) := rfl
  have hBridge3 : q11EdgeS004G000082P00LogY = N3.frac (83841472905) (2282864728457) := rfl
  have hInt4 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83841472905 : Int) * (83841472905 : Int) * (5211471368433052345600849 : Int) = (7029392578879849139025 : Int) * 2282864728457 * 2282864728457 := rfl
  have hBridge8 : (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) = N3.frac (7029392578879849139025) (5211471368433052345600849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P00LogY ^ 2) = (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) := pow_two q11EdgeS004G000082P00LogY
  have hBridge10 : (q11EdgeS004G000082P00LogY ^ 2) = N3.frac (7029392578879849139025) (5211471368433052345600849) := hBridge9.trans hBridge8
  have hInt11 : (27159433823997471224075664974013261162242829520801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (141540611756615029111347381119001618361280354742337148665258541203088760049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49412360028011096100018184820343033777950625 : Int) * (7029392578879849139025 : Int) * (141540611756615029111347381119001618361280354742337148665258541203088760049 : Int) = (347338876885840493454951461827899120253751566000147600435210640625 : Int) * 27159433823997471224075664974013261162242829520801 * 5211471368433052345600849 := rfl
  have hBridge15 : (q11EdgeS004G000082P00LogP2 * (q11EdgeS004G000082P00LogY ^ 2)) = N3.frac (347338876885840493454951461827899120253751566000147600435210640625) (141540611756615029111347381119001618361280354742337148665258541203088760049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (141540611756615029111347381119001618361280354742337148665258541203088760049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (141540611756615029111347381119001618361280354742337148665258541203088760049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (347338876885840493454951461827899120253751566000147600435210640625 : Int) * 141540611756615029111347381119001618361280354742337148665258541203088760049 = (347338876885840493454951461827899120253751566000147600435210640625 : Int) * 141540611756615029111347381119001618361280354742337148665258541203088760049 := rfl
  have hBridge19 : (q11EdgeS004G000082P00LogP2 * (q11EdgeS004G000082P00LogY ^ 2)) = q11EdgeS004G000082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P00LogY ^ 2) 2 q11EdgeS004G000082P00LogP2 q11EdgeS004G000082P00LogP3 q11EdgeS004G000082P00LogP2_exact hBridge19
theorem q11EdgeS004G000082P00LogP4_exact : (q11EdgeS004G000082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G000082P00LogP4 := by
  have hBridge1 : q11EdgeS004G000082P00LogP4 = N3.frac (2441581323537788729762010614503104580556892928377132944275254576341840078698424937890625) (737634845640097902731254603255723367965191986048691585886112216674027710895634415037696443291681601) := rfl
  have hBridge2 : q11EdgeS004G000082P00LogP3 = N3.frac (347338876885840493454951461827899120253751566000147600435210640625) (141540611756615029111347381119001618361280354742337148665258541203088760049) := rfl
  have hBridge3 : q11EdgeS004G000082P00LogY = N3.frac (83841472905) (2282864728457) := rfl
  have hInt4 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83841472905 : Int) * (83841472905 : Int) * (5211471368433052345600849 : Int) = (7029392578879849139025 : Int) * 2282864728457 * 2282864728457 := rfl
  have hBridge8 : (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) = N3.frac (7029392578879849139025) (5211471368433052345600849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P00LogY ^ 2) = (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) := pow_two q11EdgeS004G000082P00LogY
  have hBridge10 : (q11EdgeS004G000082P00LogY ^ 2) = N3.frac (7029392578879849139025) (5211471368433052345600849) := hBridge9.trans hBridge8
  have hInt11 : (141540611756615029111347381119001618361280354742337148665258541203088760049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (737634845640097902731254603255723367965191986048691585886112216674027710895634415037696443291681601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (347338876885840493454951461827899120253751566000147600435210640625 : Int) * (7029392578879849139025 : Int) * (737634845640097902731254603255723367965191986048691585886112216674027710895634415037696443291681601 : Int) = (2441581323537788729762010614503104580556892928377132944275254576341840078698424937890625 : Int) * 141540611756615029111347381119001618361280354742337148665258541203088760049 * 5211471368433052345600849 := rfl
  have hBridge15 : (q11EdgeS004G000082P00LogP3 * (q11EdgeS004G000082P00LogY ^ 2)) = N3.frac (2441581323537788729762010614503104580556892928377132944275254576341840078698424937890625) (737634845640097902731254603255723367965191986048691585886112216674027710895634415037696443291681601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (737634845640097902731254603255723367965191986048691585886112216674027710895634415037696443291681601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (737634845640097902731254603255723367965191986048691585886112216674027710895634415037696443291681601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2441581323537788729762010614503104580556892928377132944275254576341840078698424937890625 : Int) * 737634845640097902731254603255723367965191986048691585886112216674027710895634415037696443291681601 = (2441581323537788729762010614503104580556892928377132944275254576341840078698424937890625 : Int) * 737634845640097902731254603255723367965191986048691585886112216674027710895634415037696443291681601 := rfl
  have hBridge19 : (q11EdgeS004G000082P00LogP3 * (q11EdgeS004G000082P00LogY ^ 2)) = q11EdgeS004G000082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P00LogY ^ 2) 3 q11EdgeS004G000082P00LogP3 q11EdgeS004G000082P00LogP4 q11EdgeS004G000082P00LogP3_exact hBridge19
theorem q11EdgeS004G000082P00LogP5_exact : (q11EdgeS004G000082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G000082P00LogP5 := by
  have hBridge1 : q11EdgeS004G000082P00LogP5 = N3.frac (17162833636408172024895368500878795928847894000867419901469493519516411081672703286025517775007905505869140625) (3844162878411904352902146945760760809769233692196034051560097541106827693623100830239093064648743086990507274561767943279249) := rfl
  have hBridge2 : q11EdgeS004G000082P00LogP4 = N3.frac (2441581323537788729762010614503104580556892928377132944275254576341840078698424937890625) (737634845640097902731254603255723367965191986048691585886112216674027710895634415037696443291681601) := rfl
  have hBridge3 : q11EdgeS004G000082P00LogY = N3.frac (83841472905) (2282864728457) := rfl
  have hInt4 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83841472905 : Int) * (83841472905 : Int) * (5211471368433052345600849 : Int) = (7029392578879849139025 : Int) * 2282864728457 * 2282864728457 := rfl
  have hBridge8 : (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) = N3.frac (7029392578879849139025) (5211471368433052345600849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P00LogY ^ 2) = (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) := pow_two q11EdgeS004G000082P00LogY
  have hBridge10 : (q11EdgeS004G000082P00LogY ^ 2) = N3.frac (7029392578879849139025) (5211471368433052345600849) := hBridge9.trans hBridge8
  have hInt11 : (737634845640097902731254603255723367965191986048691585886112216674027710895634415037696443291681601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3844162878411904352902146945760760809769233692196034051560097541106827693623100830239093064648743086990507274561767943279249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2441581323537788729762010614503104580556892928377132944275254576341840078698424937890625 : Int) * (7029392578879849139025 : Int) * (3844162878411904352902146945760760809769233692196034051560097541106827693623100830239093064648743086990507274561767943279249 : Int) = (17162833636408172024895368500878795928847894000867419901469493519516411081672703286025517775007905505869140625 : Int) * 737634845640097902731254603255723367965191986048691585886112216674027710895634415037696443291681601 * 5211471368433052345600849 := rfl
  have hBridge15 : (q11EdgeS004G000082P00LogP4 * (q11EdgeS004G000082P00LogY ^ 2)) = N3.frac (17162833636408172024895368500878795928847894000867419901469493519516411081672703286025517775007905505869140625) (3844162878411904352902146945760760809769233692196034051560097541106827693623100830239093064648743086990507274561767943279249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3844162878411904352902146945760760809769233692196034051560097541106827693623100830239093064648743086990507274561767943279249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3844162878411904352902146945760760809769233692196034051560097541106827693623100830239093064648743086990507274561767943279249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17162833636408172024895368500878795928847894000867419901469493519516411081672703286025517775007905505869140625 : Int) * 3844162878411904352902146945760760809769233692196034051560097541106827693623100830239093064648743086990507274561767943279249 = (17162833636408172024895368500878795928847894000867419901469493519516411081672703286025517775007905505869140625 : Int) * 3844162878411904352902146945760760809769233692196034051560097541106827693623100830239093064648743086990507274561767943279249 := rfl
  have hBridge19 : (q11EdgeS004G000082P00LogP4 * (q11EdgeS004G000082P00LogY ^ 2)) = q11EdgeS004G000082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P00LogY ^ 2) 4 q11EdgeS004G000082P00LogP4 q11EdgeS004G000082P00LogP5 q11EdgeS004G000082P00LogP4_exact hBridge19
theorem q11EdgeS004G000082P00LogP6_exact : (q11EdgeS004G000082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G000082P00LogP6 := by
  have hBridge1 : q11EdgeS004G000082P00LogP6 = N3.frac (120644295396317059408569774616230675421028315734503661714246811042988842412156383628551682709301484982802411870520801713222900390625) (20033744776436828596872092990831750546942043442048629433906019107215681567077144835878983774296530248106665573099279186923745952638701476240298482401) := rfl
  have hBridge2 : q11EdgeS004G000082P00LogP5 = N3.frac (17162833636408172024895368500878795928847894000867419901469493519516411081672703286025517775007905505869140625) (3844162878411904352902146945760760809769233692196034051560097541106827693623100830239093064648743086990507274561767943279249) := rfl
  have hBridge3 : q11EdgeS004G000082P00LogY = N3.frac (83841472905) (2282864728457) := rfl
  have hInt4 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83841472905 : Int) * (83841472905 : Int) * (5211471368433052345600849 : Int) = (7029392578879849139025 : Int) * 2282864728457 * 2282864728457 := rfl
  have hBridge8 : (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) = N3.frac (7029392578879849139025) (5211471368433052345600849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P00LogY ^ 2) = (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) := pow_two q11EdgeS004G000082P00LogY
  have hBridge10 : (q11EdgeS004G000082P00LogY ^ 2) = N3.frac (7029392578879849139025) (5211471368433052345600849) := hBridge9.trans hBridge8
  have hInt11 : (3844162878411904352902146945760760809769233692196034051560097541106827693623100830239093064648743086990507274561767943279249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20033744776436828596872092990831750546942043442048629433906019107215681567077144835878983774296530248106665573099279186923745952638701476240298482401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17162833636408172024895368500878795928847894000867419901469493519516411081672703286025517775007905505869140625 : Int) * (7029392578879849139025 : Int) * (20033744776436828596872092990831750546942043442048629433906019107215681567077144835878983774296530248106665573099279186923745952638701476240298482401 : Int) = (120644295396317059408569774616230675421028315734503661714246811042988842412156383628551682709301484982802411870520801713222900390625 : Int) * 3844162878411904352902146945760760809769233692196034051560097541106827693623100830239093064648743086990507274561767943279249 * 5211471368433052345600849 := rfl
  have hBridge15 : (q11EdgeS004G000082P00LogP5 * (q11EdgeS004G000082P00LogY ^ 2)) = N3.frac (120644295396317059408569774616230675421028315734503661714246811042988842412156383628551682709301484982802411870520801713222900390625) (20033744776436828596872092990831750546942043442048629433906019107215681567077144835878983774296530248106665573099279186923745952638701476240298482401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20033744776436828596872092990831750546942043442048629433906019107215681567077144835878983774296530248106665573099279186923745952638701476240298482401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20033744776436828596872092990831750546942043442048629433906019107215681567077144835878983774296530248106665573099279186923745952638701476240298482401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120644295396317059408569774616230675421028315734503661714246811042988842412156383628551682709301484982802411870520801713222900390625 : Int) * 20033744776436828596872092990831750546942043442048629433906019107215681567077144835878983774296530248106665573099279186923745952638701476240298482401 = (120644295396317059408569774616230675421028315734503661714246811042988842412156383628551682709301484982802411870520801713222900390625 : Int) * 20033744776436828596872092990831750546942043442048629433906019107215681567077144835878983774296530248106665573099279186923745952638701476240298482401 := rfl
  have hBridge19 : (q11EdgeS004G000082P00LogP5 * (q11EdgeS004G000082P00LogY ^ 2)) = q11EdgeS004G000082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P00LogY ^ 2) 5 q11EdgeS004G000082P00LogP5 q11EdgeS004G000082P00LogP6 q11EdgeS004G000082P00LogP5_exact hBridge19
def q11EdgeS004G000082P00LogPositive : QI := ⟨((1605045385405 : Rat) / 1099511627776), ((1605045385407 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G000082P00LogPositive_exact : logPos q11EdgeS004G000082P00LogArgument q11EdgeS004G000082P00LogK = q11EdgeS004G000082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G000082P00LogArgument q11EdgeS004G000082P00LogK q11EdgeS004G000082P00LogDown q11EdgeS004G000082P00LogUp q11EdgeS004G000082P00LogY q11EdgeS004G000082P00LogH0 q11EdgeS004G000082P00LogP6 q11EdgeS004G000082P00LogPositive
    q11EdgeS004G000082P00LogDown_exact q11EdgeS004G000082P00LogUp_exact q11EdgeS004G000082P00LogY_exact q11EdgeS004G000082P00LogH0_exact q11EdgeS004G000082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P00LogDown = N3.frac (1183353100681) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G000082P00LogUp = N3.frac (591676550341) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G000082P00LogY = N3.frac (83841472905) (2282864728457) := rfl
  have hBridge7 : q11EdgeS004G000082P00LogH0 = N3.frac (296133734319658237696333492271773233078396598084481179688861573398353561238678466950352957230901992146869053767036876180973148) (296000541637716635173465314823578582352230994299094621970127510665225732408978763928410165977953217698269060141256131632502173) := rfl
  have hBridge8 : q11EdgeS004G000082P00LogP6 = N3.frac (120644295396317059408569774616230675421028315734503661714246811042988842412156383628551682709301484982802411870520801713222900390625) (20033744776436828596872092990831750546942043442048629433906019107215681567077144835878983774296530248106665573099279186923745952638701476240298482401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1183353100681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1183353100680 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G000082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2282864728457 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2282864728456 rfl
  have hInt15 : (0 : Int) * 2282864728457 ≤ (83841472905 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83841472905 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G000082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (296000541637716635173465314823578582352230994299094621970127510665225732408978763928410165977953217698269060141256131632502173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (675729196108910908424784631016436737262526821128741759224784206000435913048432250384109580142978472169408404538293281002118321281107437061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83841472905 : Int) * (296133734319658237696333492271773233078396598084481179688861573398353561238678466950352957230901992146869053767036876180973148 : Int) * (675729196108910908424784631016436737262526821128741759224784206000435913048432250384109580142978472169408404538293281002118321281107437061 : Int) = (24828288462218094744677194110147902417446638119144203727866123936373728876202918924824955443861293203292244551992010436462900064574554940 : Int) * 2282864728457 * 296000541637716635173465314823578582352230994299094621970127510665225732408978763928410165977953217698269060141256131632502173 := rfl
  have hBridge21 : (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogH0) = N3.frac (24828288462218094744677194110147902417446638119144203727866123936373728876202918924824955443861293203292244551992010436462900064574554940) (675729196108910908424784631016436737262526821128741759224784206000435913048432250384109580142978472169408404538293281002118321281107437061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (675729196108910908424784631016436737262526821128741759224784206000435913048432250384109580142978472169408404538293281002118321281107437061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (675729196108910908424784631016436737262526821128741759224784206000435913048432250384109580142978472169408404538293281002118321281107437061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (24828288462218094744677194110147902417446638119144203727866123936373728876202918924824955443861293203292244551992010436462900064574554940 : Int) * (675729196108910908424784631016436737262526821128741759224784206000435913048432250384109580142978472169408404538293281002118321281107437061 : Int) = (49656576924436189489354388220295804834893276238288407455732247872747457752405837849649910887722586406584489103984020872925800129149109880 : Int) * 1 * 675729196108910908424784631016436737262526821128741759224784206000435913048432250384109580142978472169408404538293281002118321281107437061 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogH0)) = N3.frac (49656576924436189489354388220295804834893276238288407455732247872747457752405837849649910887722586406584489103984020872925800129149109880) (675729196108910908424784631016436737262526821128741759224784206000435913048432250384109580142978472169408404538293281002118321281107437061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20033744776436828596872092990831750546942043442048629433906019107215681567077144835878983774296530248106665573099279186923745952638701476240298482401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (45734329329037302886812662885076377202918809234049042048422881938051780469957746476929736124822557501041309941904996264959109049335802028186394032306988058385257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83841472905 : Int) * (120644295396317059408569774616230675421028315734503661714246811042988842412156383628551682709301484982802411870520801713222900390625 : Int) * (45734329329037302886812662885076377202918809234049042048422881938051780469957746476929736124822557501041309941904996264959109049335802028186394032306988058385257 : Int) = (10114995423613132973192878083288660946541995000892173927238309860543403821316124280616001490264057444661892805810920165078055383326099853515625 : Int) * 2282864728457 * 20033744776436828596872092990831750546942043442048629433906019107215681567077144835878983774296530248106665573099279186923745952638701476240298482401 := rfl
  have hBridge31 : (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogP6) = N3.frac (10114995423613132973192878083288660946541995000892173927238309860543403821316124280616001490264057444661892805810920165078055383326099853515625) (45734329329037302886812662885076377202918809234049042048422881938051780469957746476929736124822557501041309941904996264959109049335802028186394032306988058385257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2282864728457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (83841472905 : Int) * (83841472905 : Int) * (5211471368433052345600849 : Int) = (7029392578879849139025 : Int) * 2282864728457 * 2282864728457 := rfl
  have hBridge36 : (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) = N3.frac (7029392578879849139025) (5211471368433052345600849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G000082P00LogY ^ 2) = (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogY) := pow_two q11EdgeS004G000082P00LogY
  have hBridge38 : (q11EdgeS004G000082P00LogY ^ 2) = N3.frac (7029392578879849139025) (5211471368433052345600849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5211471368433052345600849 - (7029392578879849139025 : Int) * 1) * (5211471368433052345600849 : Int) = (5204441975854172496461824 : Int) * 1 * 5211471368433052345600849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G000082P00LogY ^ 2)) = N3.frac (5204441975854172496461824) (5211471368433052345600849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (45734329329037302886812662885076377202918809234049042048422881938051780469957746476929736124822557501041309941904996264959109049335802028186394032306988058385257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5211471368433052345600849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (45672641461550803866413248607161787769496853308752001460582109798482344398437769791316018587024865928434667437455000625804041839260167063720451743388096561938432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5204441975854172496461824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10114995423613132973192878083288660946541995000892173927238309860543403821316124280616001490264057444661892805810920165078055383326099853515625 : Int) * 5211471368433052345600849 * (45672641461550803866413248607161787769496853308752001460582109798482344398437769791316018587024865928434667437455000625804041839260167063720451743388096561938432 : Int) = (10114995423613132973192878083288660946541995000892173927238309860543403821316124280616001490264057444661892805810920165078055383326099853515625 : Int) * 45734329329037302886812662885076377202918809234049042048422881938051780469957746476929736124822557501041309941904996264959109049335802028186394032306988058385257 * (5204441975854172496461824 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogP6) / ((1 : Rat) - (q11EdgeS004G000082P00LogY ^ 2))) = N3.frac (10114995423613132973192878083288660946541995000892173927238309860543403821316124280616001490264057444661892805810920165078055383326099853515625) (45672641461550803866413248607161787769496853308752001460582109798482344398437769791316018587024865928434667437455000625804041839260167063720451743388096561938432) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (45672641461550803866413248607161787769496853308752001460582109798482344398437769791316018587024865928434667437455000625804041839260167063720451743388096561938432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (22836320730775401933206624303580893884748426654376000730291054899241172199218884895658009293512432964217333718727500312902020919630083531860225871694048280969216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10114995423613132973192878083288660946541995000892173927238309860543403821316124280616001490264057444661892805810920165078055383326099853515625 : Int) * (22836320730775401933206624303580893884748426654376000730291054899241172199218884895658009293512432964217333718727500312902020919630083531860225871694048280969216 : Int) = (10114995423613132973192878083288660946541995000892173927238309860543403821316124280616001490264057444661892805810920165078055383326099853515625 : Int) * 1 * 45672641461550803866413248607161787769496853308752001460582109798482344398437769791316018587024865928434667437455000625804041839260167063720451743388096561938432 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogP6) / ((1 : Rat) - (q11EdgeS004G000082P00LogY ^ 2)))) = N3.frac (10114995423613132973192878083288660946541995000892173927238309860543403821316124280616001490264057444661892805810920165078055383326099853515625) (22836320730775401933206624303580893884748426654376000730291054899241172199218884895658009293512432964217333718727500312902020919630083531860225871694048280969216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G000082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G000082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G000082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G000082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((591676550341 : Int) * 1099511627776 - (1183353100681 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G000082P00LogUp - q11EdgeS004G000082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1183353100681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1183353100681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1183353100681 : Int) = (1 : Int) * 1099511627776 * (1183353100681 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G000082P00LogUp - q11EdgeS004G000082P00LogDown) / q11EdgeS004G000082P00LogDown) = N3.frac (1) (1183353100681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (675729196108910908424784631016436737262526821128741759224784206000435913048432250384109580142978472169408404538293281002118321281107437061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (22836320730775401933206624303580893884748426654376000730291054899241172199218884895658009293512432964217333718727500312902020919630083531860225871694048280969216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1758396696269705948856910071375728829125628852386952056232411227241570259339854136965666715600457338244734696342017524093455610811516431953237392120441717634629632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((49656576924436189489354388220295804834893276238288407455732247872747457752405837849649910887722586406584489103984020872925800129149109880 : Int) * 22836320730775401933206624303580893884748426654376000730291054899241172199218884895658009293512432964217333718727500312902020919630083531860225871694048280969216 - (10114995423613132973192878083288660946541995000892173927238309860543403821316124280616001490264057444661892805810920165078055383326099853515625 : Int) * 675729196108910908424784631016436737262526821128741759224784206000435913048432250384109580142978472169408404538293281002118321281107437061) * (1758396696269705948856910071375728829125628852386952056232411227241570259339854136965666715600457338244734696342017524093455610811516431953237392120441717634629632 : Int) = (129217386661383694253517380409066088858418976566482025790597343611217836032225928611844156623221806201674399904169635559934496453411894523034593114501320779907435 : Int) * 675729196108910908424784631016436737262526821128741759224784206000435913048432250384109580142978472169408404538293281002118321281107437061 * 22836320730775401933206624303580893884748426654376000730291054899241172199218884895658009293512432964217333718727500312902020919630083531860225871694048280969216 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogP6) / ((1 : Rat) - (q11EdgeS004G000082P00LogY ^ 2))))) = N3.frac (129217386661383694253517380409066088858418976566482025790597343611217836032225928611844156623221806201674399904169635559934496453411894523034593114501320779907435) (1758396696269705948856910071375728829125628852386952056232411227241570259339854136965666715600457338244734696342017524093455610811516431953237392120441717634629632) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G000082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1758396696269705948856910071375728829125628852386952056232411227241570259339854136965666715600457338244734696342017524093455610811516431953237392120441717634629632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (838468883643010115078406367957939543307127405351139095417218793507371072454382961733659131813267392275206897898682367369392209440000740028971382198544367616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((129217386661383694253517380409066088858418976566482025790597343611217836032225928611844156623221806201674399904169635559934496453411894523034593114501320779907435 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1758396696269705948856910071375728829125628852386952056232411227241570259339854136965666715600457338244734696342017524093455610811516431953237392120441717634629632) * (838468883643010115078406367957939543307127405351139095417218793507371072454382961733659131813267392275206897898682367369392209440000740028971382198544367616000000000000000000000 : Int) = (1223980336814843203713151165874964037091605212336092442305097986897510919524352339960105207379167232883527211933008935289606668379242256178069101079105753448952114655375857014119 : Int) * 1758396696269705948856910071375728829125628852386952056232411227241570259339854136965666715600457338244734696342017524093455610811516431953237392120441717634629632 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogP6) / ((1 : Rat) - (q11EdgeS004G000082P00LogY ^ 2))))) + ((q11EdgeS004G000082P00LogK : Rat) * L2.lo)) = N3.frac (1223980336814843203713151165874964037091605212336092442305097986897510919524352339960105207379167232883527211933008935289606668379242256178069101079105753448952114655375857014119) (838468883643010115078406367957939543307127405351139095417218793507371072454382961733659131813267392275206897898682367369392209440000740028971382198544367616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (675729196108910908424784631016436737262526821128741759224784206000435913048432250384109580142978472169408404538293281002118321281107437061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (22836320730775401933206624303580893884748426654376000730291054899241172199218884895658009293512432964217333718727500312902020919630083531860225871694048280969216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1758396696269705948856910071375728829125628852386952056232411227241570259339854136965666715600457338244734696342017524093455610811516431953237392120441717634629632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((49656576924436189489354388220295804834893276238288407455732247872747457752405837849649910887722586406584489103984020872925800129149109880 : Int) * 22836320730775401933206624303580893884748426654376000730291054899241172199218884895658009293512432964217333718727500312902020919630083531860225871694048280969216 + (10114995423613132973192878083288660946541995000892173927238309860543403821316124280616001490264057444661892805810920165078055383326099853515625 : Int) * 675729196108910908424784631016436737262526821128741759224784206000435913048432250384109580142978472169408404538293281002118321281107437061) * (1758396696269705948856910071375728829125628852386952056232411227241570259339854136965666715600457338244734696342017524093455610811516431953237392120441717634629632 : Int) = (129217386661383695811226675645488566730122201392935811558064573748612620826925647135528345105904945416538629404834482037865988548293599945055122146720698221313685 : Int) * 675729196108910908424784631016436737262526821128741759224784206000435913048432250384109580142978472169408404538293281002118321281107437061 * 22836320730775401933206624303580893884748426654376000730291054899241172199218884895658009293512432964217333718727500312902020919630083531860225871694048280969216 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogP6) / ((1 : Rat) - (q11EdgeS004G000082P00LogY ^ 2))))) = N3.frac (129217386661383695811226675645488566730122201392935811558064573748612620826925647135528345105904945416538629404834482037865988548293599945055122146720698221313685) (1758396696269705948856910071375728829125628852386952056232411227241570259339854136965666715600457338244734696342017524093455610811516431953237392120441717634629632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1758396696269705948856910071375728829125628852386952056232411227241570259339854136965666715600457338244734696342017524093455610811516431953237392120441717634629632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1183353100681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1758396696269705948856910071375728829125628852386952056232411227241570259339854136965666715600457338244734696342017524093455610811516431953237392120441717634629632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((129217386661383695811226675645488566730122201392935811558064573748612620826925647135528345105904945416538629404834482037865988548293599945055122146720698221313685 : Int) * 1183353100681 + (1 : Int) * 1758396696269705948856910071375728829125628852386952056232411227241570259339854136965666715600457338244734696342017524093455610811516431953237392120441717634629632) * (1758396696269705948856910071375728829125628852386952056232411227241570259339854136965666715600457338244734696342017524093455610811516431953237392120441717634629632 : Int) = (129217386662869640027925628762089962373544421181733506156756817031300597519369397130171246189794319667953353778338305535675656450532645728927008106318457380126357 : Int) * 1758396696269705948856910071375728829125628852386952056232411227241570259339854136965666715600457338244734696342017524093455610811516431953237392120441717634629632 * 1183353100681 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogP6) / ((1 : Rat) - (q11EdgeS004G000082P00LogY ^ 2))))) + ((q11EdgeS004G000082P00LogUp - q11EdgeS004G000082P00LogDown) / q11EdgeS004G000082P00LogDown)) = N3.frac (129217386662869640027925628762089962373544421181733506156756817031300597519369397130171246189794319667953353778338305535675656450532645728927008106318457380126357) (1758396696269705948856910071375728829125628852386952056232411227241570259339854136965666715600457338244734696342017524093455610811516431953237392120441717634629632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G000082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1758396696269705948856910071375728829125628852386952056232411227241570259339854136965666715600457338244734696342017524093455610811516431953237392120441717634629632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (838468883643010115078406367957939543307127405351139095417218793507371072454382961733659131813267392275206897898682367369392209440000740028971382198544367616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((129217386662869640027925628762089962373544421181733506156756817031300597519369397130171246189794319667953353778338305535675656450532645728927008106318457380126357 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1758396696269705948856910071375728829125628852386952056232411227241570259339854136965666715600457338244734696342017524093455610811516431953237392120441717634629632) * (838468883643010115078406367957939543307127405351139095417218793507371072454382961733659131813267392275206897898682367369392209440000740028971382198544367616000000000000000000000 : Int) = (1223980336815551757875140874654090817321573886403591096682277481337998144865962433540737526870197077997381757195045060783719936940512391225065850105137328396369086235996090280601 : Int) * 1758396696269705948856910071375728829125628852386952056232411227241570259339854136965666715600457338244734696342017524093455610811516431953237392120441717634629632 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogP6) / ((1 : Rat) - (q11EdgeS004G000082P00LogY ^ 2))))) + ((q11EdgeS004G000082P00LogUp - q11EdgeS004G000082P00LogDown) / q11EdgeS004G000082P00LogDown)) + ((q11EdgeS004G000082P00LogK : Rat) * L2.hi)) = N3.frac (1223980336815551757875140874654090817321573886403591096682277481337998144865962433540737526870197077997381757195045060783719936940512391225065850105137328396369086235996090280601) (838468883643010115078406367957939543307127405351139095417218793507371072454382961733659131813267392275206897898682367369392209440000740028971382198544367616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (838468883643010115078406367957939543307127405351139095417218793507371072454382961733659131813267392275206897898682367369392209440000740028971382198544367616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1605045385405 : Int) * 838468883643010115078406367957939543307127405351139095417218793507371072454382961733659131813267392275206897898682367369392209440000740028971382198544367616000000000000000000000 ≤ (1223980336814843203713151165874964037091605212336092442305097986897510919524352339960105207379167232883527211933008935289606668379242256178069101079105753448952114655375857014119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209719442523455117276574590973293235166408074396645498615436513061900884423519283558752932409903744948460929744163123214413776505966833518444366889544661729693814685008704569344 rfl
  have hInt114 : (1223980336814843203713151165874964037091605212336092442305097986897510919524352339960105207379167232883527211933008935289606668379242256178069101079105753448952114655375857014119 : Int) * 1099511627776 < ((1605045385405 : Int)+1) * 838468883643010115078406367957939543307127405351139095417218793507371072454382961733659131813267392275206897898682367369392209440000740028971382198544367616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628749441119554997801831776984646308140719330954493596801782280445470188030863678174906199403363647326745968154519244154978432934033906510527015308999705886306185314991295430655 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogP6) / ((1 : Rat) - (q11EdgeS004G000082P00LogY ^ 2))))) + ((q11EdgeS004G000082P00LogK : Rat) * L2.lo))) = N3.frac (1605045385405) 1099511627776 := root129_rdn_cert (1605045385405 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (838468883643010115078406367957939543307127405351139095417218793507371072454382961733659131813267392275206897898682367369392209440000740028971382198544367616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1605045385407 : Int)-1) * 838468883643010115078406367957939543307127405351139095417218793507371072454382961733659131813267392275206897898682367369392209440000740028971382198544367616000000000000000000000 < (1223980336815551757875140874654090817321573886403591096682277481337998144865962433540737526870197077997381757195045060783719936940512391225065850105137328396369086235996090280601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150314098897209288896052005542026133303125039987759803187069213441961469521866232761810632328007463430862829994172977366993342644707875281592552698376323329778109195458105573375 rfl
  have hInt118 : (1223980336815551757875140874654090817321573886403591096682277481337998144865962433540737526870197077997381757195045060783719936940512391225065850105137328396369086235996090280601 : Int) * 1099511627776 ≤ (1605045385407 : Int) * 838468883643010115078406367957939543307127405351139095417218793507371072454382961733659131813267392275206897898682367369392209440000740028971382198544367616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 688154784745800826182354362415913410004002365363379292230149580065409602932516728971848499485259928844344067904509390002398866795292864747378829500168044286221890804541894426624 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogP6) / ((1 : Rat) - (q11EdgeS004G000082P00LogY ^ 2))))) + ((q11EdgeS004G000082P00LogUp - q11EdgeS004G000082P00LogDown) / q11EdgeS004G000082P00LogDown)) + ((q11EdgeS004G000082P00LogK : Rat) * L2.hi))) = N3.frac (1605045385407) 1099511627776 := root129_rup_cert (1605045385407 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G000082P00LogPositive.lo = N3.frac (1605045385405) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G000082P00LogPositive.hi = N3.frac (1605045385407) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1605045385405 : Int) * 1099511627776 = (1605045385405 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogP6) / ((1 : Rat) - (q11EdgeS004G000082P00LogY ^ 2))))) + ((q11EdgeS004G000082P00LogK : Rat) * L2.lo))) = q11EdgeS004G000082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1605045385407 : Int) * 1099511627776 = (1605045385407 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P00LogY * q11EdgeS004G000082P00LogP6) / ((1 : Rat) - (q11EdgeS004G000082P00LogY ^ 2))))) + ((q11EdgeS004G000082P00LogUp - q11EdgeS004G000082P00LogDown) / q11EdgeS004G000082P00LogDown)) + ((q11EdgeS004G000082P00LogK : Rat) * L2.hi))) = q11EdgeS004G000082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G000082P00LogValue : QI := ⟨((1605045385405 : Rat) / 1099511627776), ((1605045385407 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G000082P00LogValue_exact : logI q11EdgeS004G000082P00LogArgument = q11EdgeS004G000082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G000082P00LogArgument q11EdgeS004G000082P00LogK q11EdgeS004G000082P00LogPositive q11EdgeS004G000082P00LogValue q11EdgeS004G000082P00LogK_exact q11EdgeS004G000082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P00LogArgument = N3.frac (195090125709177723570522979872079367272561) (45316960245862823602998225225714025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45316960245862823602998225225714025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45316960245862823602998225225714024999999 rfl
  have hInt7 : (0 : Int) * 45316960245862823602998225225714025000000 < (195090125709177723570522979872079367272561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195090125709177723570522979872079367272560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G000082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082P00LogPositive.lo = N3.frac (1605045385405) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G000082P00LogPositive.hi = N3.frac (1605045385407) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G000082P00LogValue.lo = N3.frac (1605045385405) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G000082P00LogValue.hi = N3.frac (1605045385407) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1605045385405 : Int) * 1099511627776 = (1605045385405 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G000082P00LogPositive.lo = q11EdgeS004G000082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1605045385407 : Int) * 1099511627776 = (1605045385407 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G000082P00LogPositive.hi = q11EdgeS004G000082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G000082P00AtanMagnitude : Rat := ((426126302077819161831 : Rat) / 116217470230000000000)
def q11EdgeS004G000082P00AtanReduced : Rat := ((116217470230000000000 : Rat) / 426126302077819161831)
def q11EdgeS004G000082P00AtanRatio : Rat := ((38743578842180838169 : Rat) / 1820722678541276647324)
def q11EdgeS004G000082P00AtanDown : Rat := ((23396762143 : Rat) / 1099511627776)
def q11EdgeS004G000082P00AtanUp : Rat := ((731148817 : Rat) / 34359738368)
def q11EdgeS004G000082P00AtanIndex : Nat := 1
theorem q11EdgeS004G000082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G000082P00AtanArgument = q11EdgeS004G000082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G000082P00AtanArgument = N3.frac (426126302077819161831) (116217470230000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (0 : Int) * 116217470230000000000 ≤ (426126302077819161831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 426126302077819161831 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G000082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G000082P00AtanMagnitude = N3.frac (426126302077819161831) (116217470230000000000) := rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (426126302077819161831 : Int) * 116217470230000000000 = (426126302077819161831 : Int) * 116217470230000000000 := rfl
  have hBridge11 : q11EdgeS004G000082P00AtanArgument = q11EdgeS004G000082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G000082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G000082P00AtanMagnitude = q11EdgeS004G000082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G000082P00AtanMagnitude = N3.frac (426126302077819161831) (116217470230000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (1 : Int) * 116217470230000000000 < (426126302077819161831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309908831847819161830 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G000082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (426126302077819161831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (426126302077819161831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 116217470230000000000 * (426126302077819161831 : Int) = (116217470230000000000 : Int) * 1 * (426126302077819161831 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G000082P00AtanMagnitude) = N3.frac (116217470230000000000) (426126302077819161831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G000082P00AtanReduced = N3.frac (116217470230000000000) (426126302077819161831) := rfl
  have hInt14 : (426126302077819161831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (426126302077819161831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (116217470230000000000 : Int) * 426126302077819161831 = (116217470230000000000 : Int) * 426126302077819161831 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G000082P00AtanMagnitude) = q11EdgeS004G000082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G000082P00AtanIndex_exact : atIdx q11EdgeS004G000082P00AtanReduced = q11EdgeS004G000082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G000082P00AtanReduced = N3.frac (116217470230000000000) (426126302077819161831) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (426126302077819161831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426126302077819161830 rfl
  have hInt12 : (1 : Int) * 426126302077819161831 ≤ (116217470230000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 503613459762180838169 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G000082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (426126302077819161831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426126302077819161830 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (116217470230000000000 : Int) * 8 < (3 : Int) * 426126302077819161831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348639144393457485492 rfl
  have hBridge25 : q11EdgeS004G000082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G000082P00AtanIndex]
theorem q11EdgeS004G000082P00AtanRatio_exact : (q11EdgeS004G000082P00AtanReduced - (q11EdgeS004G000082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G000082P00AtanReduced * ((q11EdgeS004G000082P00AtanIndex : Rat) / 4)) = q11EdgeS004G000082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G000082P00AtanReduced = N3.frac (116217470230000000000) (426126302077819161831) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G000082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G000082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G000082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G000082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (426126302077819161831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1704505208311276647324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((116217470230000000000 : Int) * 4 - (1 : Int) * 426126302077819161831) * (1704505208311276647324 : Int) = (38743578842180838169 : Int) * 426126302077819161831 * 4 := rfl
  have hBridge16 : (q11EdgeS004G000082P00AtanReduced - ((q11EdgeS004G000082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (38743578842180838169) (1704505208311276647324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (426126302077819161831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (426126302077819161831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116217470230000000000 : Int) * (1 : Int) * (426126302077819161831 : Int) = (29054367557500000000 : Int) * 426126302077819161831 * 4 := rfl
  have hBridge22 : (q11EdgeS004G000082P00AtanReduced * ((q11EdgeS004G000082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (29054367557500000000) (426126302077819161831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (426126302077819161831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (426126302077819161831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 426126302077819161831 + (29054367557500000000 : Int) * 1) * (426126302077819161831 : Int) = (455180669635319161831 : Int) * 1 * 426126302077819161831 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G000082P00AtanReduced * ((q11EdgeS004G000082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (455180669635319161831) (426126302077819161831) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1704505208311276647324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (426126302077819161831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1820722678541276647324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (455180669635319161831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (38743578842180838169 : Int) * 426126302077819161831 * (1820722678541276647324 : Int) = (38743578842180838169 : Int) * 1704505208311276647324 * (455180669635319161831 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082P00AtanReduced - ((q11EdgeS004G000082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082P00AtanReduced * ((q11EdgeS004G000082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38743578842180838169) (1820722678541276647324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G000082P00AtanRatio = N3.frac (38743578842180838169) (1820722678541276647324) := rfl
  have hInt35 : (1820722678541276647324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1820722678541276647324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (38743578842180838169 : Int) * 1820722678541276647324 = (38743578842180838169 : Int) * 1820722678541276647324 := rfl
  have hBridge38 : ((q11EdgeS004G000082P00AtanReduced - ((q11EdgeS004G000082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082P00AtanReduced * ((q11EdgeS004G000082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G000082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G000082P00AtanDown_exact : rdn q11EdgeS004G000082P00AtanRatio = q11EdgeS004G000082P00AtanDown := by
  have hBridge1 : q11EdgeS004G000082P00AtanRatio = N3.frac (38743578842180838169) (1820722678541276647324) := rfl
  have hInt2 : 0 < (1820722678541276647324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23396762143 : Int) * 1820722678541276647324 ≤ (38743578842180838169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 437946859953095926812 rfl
  have hInt4 : (38743578842180838169 : Int) * 1099511627776 < ((23396762143 : Int)+1) * 1820722678541276647324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1382775818588180720511 rfl
  have hBridge5 : (rdn q11EdgeS004G000082P00AtanRatio) = N3.frac (23396762143) 1099511627776 := root129_rdn_cert (23396762143 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082P00AtanDown = N3.frac (23396762143) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23396762143 : Int) * 1099511627776 = (23396762143 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G000082P00AtanRatio) = q11EdgeS004G000082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G000082P00AtanUp_exact : rup q11EdgeS004G000082P00AtanRatio = q11EdgeS004G000082P00AtanUp := by
  have hBridge1 : q11EdgeS004G000082P00AtanRatio = N3.frac (38743578842180838169) (1820722678541276647324) := rfl
  have hInt2 : 0 < (1820722678541276647324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23396762144 : Int)-1) * 1820722678541276647324 < (38743578842180838169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 437946859953095926811 rfl
  have hInt4 : (38743578842180838169 : Int) * 1099511627776 ≤ (23396762144 : Int) * 1820722678541276647324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1382775818588180720512 rfl
  have hBridge5 : (rup q11EdgeS004G000082P00AtanRatio) = N3.frac (23396762144) 1099511627776 := root129_rup_cert (23396762144 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082P00AtanUp = N3.frac (731148817) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23396762144 : Int) * 34359738368 = (731148817 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G000082P00AtanRatio) = q11EdgeS004G000082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G000082P00AtanH0 : Rat := ((8946145702045673404845658717188551320970288576819235258043285895005536217423318131953697616165326180072298581880634931456133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G000082P00AtanH1 : Rat := ((2466394982561166851904975287730349961282060175983929397980064750692677021725935515129395548583683643 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G000082P00AtanH2 : Rat := ((1224029136308521466240600118643966713260523199426008426795556845038805310213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G000082P00AtanH3 : Rat := ((144637724203312206957547402704611782667105276776639 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G000082P00AtanH4 : Rat := ((13293257339451935860195895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G000082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082P00AtanP1 : Rat := ((547408478776117952449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G000082P00AtanP2 : Rat := ((299656042635983578799526001357628225097601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G000082P00AtanP3 : Rat := ((164034258455435313153251415351680566015937977110998161301974849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G000082P00AtanP4 : Rat := ((89793743888258408404597258588479899614620697940125496834679471833662369785975955201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G000082P00AtanP5 : Rat := ((49153856745483874064748017310475847275801902394994313620331219895739249345169089332248334783747072237249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G000082P00AtanP6 : Rat := ((26907237947024551527603796876325643059146088125112199108902118853019559931573025304988994924235990208300172905694187428572801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G000082P00AtanH6_exact : hsum (-q11EdgeS004G000082P00AtanDown ^ 2) 6 0 = q11EdgeS004G000082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G000082P00AtanDown = N3.frac (23396762143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23396762143 : Int) * (23396762143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (547408478776117952449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P00AtanDown ^ 2) = (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) := pow_two q11EdgeS004G000082P00AtanDown
  have hBridge8 : (q11EdgeS004G000082P00AtanDown ^ 2) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P00AtanDown ^ 2)) = N3.frac (-547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G000082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G000082P00AtanH5_exact : hsum (-q11EdgeS004G000082P00AtanDown ^ 2) 5 1 = q11EdgeS004G000082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G000082P00AtanDown = N3.frac (23396762143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23396762143 : Int) * (23396762143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (547408478776117952449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P00AtanDown ^ 2) = (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) := pow_two q11EdgeS004G000082P00AtanDown
  have hBridge8 : (q11EdgeS004G000082P00AtanDown ^ 2) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P00AtanDown ^ 2)) = N3.frac (-547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-547408478776117952449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P00AtanDown ^ 2)) * q11EdgeS004G000082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082P00AtanDown ^ 2)) * q11EdgeS004G000082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082P00AtanDown ^ 2)) * q11EdgeS004G000082P00AtanH6)) = q11EdgeS004G000082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P00AtanDown ^ 2) 5 0 q11EdgeS004G000082P00AtanH6 q11EdgeS004G000082P00AtanH5 q11EdgeS004G000082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cea56a856679cb4e : q11EdgeS004G000082P00AtanH4 = N3.frac (13293257339451935860195895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P00AtanH4_exact : hsum (-q11EdgeS004G000082P00AtanDown ^ 2) 4 2 = q11EdgeS004G000082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G000082P00AtanDown = N3.frac (23396762143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23396762143 : Int) * (23396762143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (547408478776117952449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P00AtanDown ^ 2) = (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) := pow_two q11EdgeS004G000082P00AtanDown
  have hBridge8 : (q11EdgeS004G000082P00AtanDown ^ 2) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P00AtanDown ^ 2)) = N3.frac (-547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P00AtanH4 = N3.frac (13293257339451935860195895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cea56a856679cb4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-547408478776117952449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-547408478776117952449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P00AtanDown ^ 2)) * q11EdgeS004G000082P00AtanH5) = N3.frac (-547408478776117952449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-547408478776117952449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293257339451935860195895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082P00AtanDown ^ 2)) * q11EdgeS004G000082P00AtanH5)) = N3.frac (13293257339451935860195895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293257339451935860195895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293257339451935860195895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082P00AtanDown ^ 2)) * q11EdgeS004G000082P00AtanH5)) = q11EdgeS004G000082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P00AtanDown ^ 2) 4 1 q11EdgeS004G000082P00AtanH5 q11EdgeS004G000082P00AtanH4 q11EdgeS004G000082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_502854495f80e880 : q11EdgeS004G000082P00AtanH3 = N3.frac (144637724203312206957547402704611782667105276776639) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P00AtanH3_exact : hsum (-q11EdgeS004G000082P00AtanDown ^ 2) 3 3 = q11EdgeS004G000082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G000082P00AtanDown = N3.frac (23396762143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23396762143 : Int) * (23396762143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (547408478776117952449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P00AtanDown ^ 2) = (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) := pow_two q11EdgeS004G000082P00AtanDown
  have hBridge8 : (q11EdgeS004G000082P00AtanDown ^ 2) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P00AtanDown ^ 2)) = N3.frac (-547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P00AtanH3 = N3.frac (144637724203312206957547402704611782667105276776639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_502854495f80e880
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P00AtanH4 = N3.frac (13293257339451935860195895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cea56a856679cb4e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-547408478776117952449 : Int) * (13293257339451935860195895 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7276841778168849231056533471462325547434996855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P00AtanDown ^ 2)) * q11EdgeS004G000082P00AtanH4) = N3.frac (-7276841778168849231056533471462325547434996855) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7276841778168849231056533471462325547434996855 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144637724203312206957547402704611782667105276776639 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082P00AtanDown ^ 2)) * q11EdgeS004G000082P00AtanH4)) = N3.frac (144637724203312206957547402704611782667105276776639) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144637724203312206957547402704611782667105276776639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144637724203312206957547402704611782667105276776639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082P00AtanDown ^ 2)) * q11EdgeS004G000082P00AtanH4)) = q11EdgeS004G000082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P00AtanDown ^ 2) 3 2 q11EdgeS004G000082P00AtanH4 q11EdgeS004G000082P00AtanH3 q11EdgeS004G000082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7ecf728761de09c9 : q11EdgeS004G000082P00AtanH2 = N3.frac (1224029136308521466240600118643966713260523199426008426795556845038805310213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P00AtanH2_exact : hsum (-q11EdgeS004G000082P00AtanDown ^ 2) 2 4 = q11EdgeS004G000082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G000082P00AtanDown = N3.frac (23396762143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23396762143 : Int) * (23396762143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (547408478776117952449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P00AtanDown ^ 2) = (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) := pow_two q11EdgeS004G000082P00AtanDown
  have hBridge8 : (q11EdgeS004G000082P00AtanDown ^ 2) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P00AtanDown ^ 2)) = N3.frac (-547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P00AtanH2 = N3.frac (1224029136308521466240600118643966713260523199426008426795556845038805310213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ecf728761de09c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P00AtanH3 = N3.frac (144637724203312206957547402704611782667105276776639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_502854495f80e880
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-547408478776117952449 : Int) * (144637724203312206957547402704611782667105276776639 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-79175916579774832125009874175163641584628221759102236543250491396038911 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P00AtanDown ^ 2)) * q11EdgeS004G000082P00AtanH3) = N3.frac (-79175916579774832125009874175163641584628221759102236543250491396038911) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-79175916579774832125009874175163641584628221759102236543250491396038911 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224029136308521466240600118643966713260523199426008426795556845038805310213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082P00AtanDown ^ 2)) * q11EdgeS004G000082P00AtanH3)) = N3.frac (1224029136308521466240600118643966713260523199426008426795556845038805310213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224029136308521466240600118643966713260523199426008426795556845038805310213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224029136308521466240600118643966713260523199426008426795556845038805310213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082P00AtanDown ^ 2)) * q11EdgeS004G000082P00AtanH3)) = q11EdgeS004G000082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P00AtanDown ^ 2) 2 3 q11EdgeS004G000082P00AtanH3 q11EdgeS004G000082P00AtanH2 q11EdgeS004G000082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2ad2d2041f4c2e23 : q11EdgeS004G000082P00AtanH1 = N3.frac (2466394982561166851904975287730349961282060175983929397980064750692677021725935515129395548583683643) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P00AtanH1_exact : hsum (-q11EdgeS004G000082P00AtanDown ^ 2) 1 5 = q11EdgeS004G000082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G000082P00AtanDown = N3.frac (23396762143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23396762143 : Int) * (23396762143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (547408478776117952449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P00AtanDown ^ 2) = (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) := pow_two q11EdgeS004G000082P00AtanDown
  have hBridge8 : (q11EdgeS004G000082P00AtanDown ^ 2) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P00AtanDown ^ 2)) = N3.frac (-547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P00AtanH1 = N3.frac (2466394982561166851904975287730349961282060175983929397980064750692677021725935515129395548583683643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2ad2d2041f4c2e23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P00AtanH2 = N3.frac (1224029136308521466240600118643966713260523199426008426795556845038805310213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ecf728761de09c9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-547408478776117952449 : Int) * (1224029136308521466240600118643966713260523199426008426795556845038805310213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-670043927484293261274782895482731084063547338004551308768306341986761550704320147125661828061637 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P00AtanDown ^ 2)) * q11EdgeS004G000082P00AtanH2) = N3.frac (-670043927484293261274782895482731084063547338004551308768306341986761550704320147125661828061637) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-670043927484293261274782895482731084063547338004551308768306341986761550704320147125661828061637 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466394982561166851904975287730349961282060175983929397980064750692677021725935515129395548583683643 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082P00AtanDown ^ 2)) * q11EdgeS004G000082P00AtanH2)) = N3.frac (2466394982561166851904975287730349961282060175983929397980064750692677021725935515129395548583683643) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466394982561166851904975287730349961282060175983929397980064750692677021725935515129395548583683643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466394982561166851904975287730349961282060175983929397980064750692677021725935515129395548583683643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082P00AtanDown ^ 2)) * q11EdgeS004G000082P00AtanH2)) = q11EdgeS004G000082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P00AtanDown ^ 2) 1 4 q11EdgeS004G000082P00AtanH2 q11EdgeS004G000082P00AtanH1 q11EdgeS004G000082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9c8628094cb8cba8 : q11EdgeS004G000082P00AtanH0 = N3.frac (8946145702045673404845658717188551320970288576819235258043285895005536217423318131953697616165326180072298581880634931456133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P00AtanH0_exact : hsum (-q11EdgeS004G000082P00AtanDown ^ 2) 0 6 = q11EdgeS004G000082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G000082P00AtanDown = N3.frac (23396762143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23396762143 : Int) * (23396762143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (547408478776117952449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P00AtanDown ^ 2) = (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) := pow_two q11EdgeS004G000082P00AtanDown
  have hBridge8 : (q11EdgeS004G000082P00AtanDown ^ 2) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P00AtanDown ^ 2)) = N3.frac (-547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P00AtanH0 = N3.frac (8946145702045673404845658717188551320970288576819235258043285895005536217423318131953697616165326180072298581880634931456133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c8628094cb8cba8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P00AtanH1 = N3.frac (2466394982561166851904975287730349961282060175983929397980064750692677021725935515129395548583683643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2ad2d2041f4c2e23
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-547408478776117952449 : Int) * (2466394982561166851904975287730349961282060175983929397980064750692677021725935515129395548583683643 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1350125525464858312101213801884823582141995334024213914948775407807792865036607438023532950351405853105909004935133091707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P00AtanDown ^ 2)) * q11EdgeS004G000082P00AtanH1) = N3.frac (-1350125525464858312101213801884823582141995334024213914948775407807792865036607438023532950351405853105909004935133091707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1350125525464858312101213801884823582141995334024213914948775407807792865036607438023532950351405853105909004935133091707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946145702045673404845658717188551320970288576819235258043285895005536217423318131953697616165326180072298581880634931456133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082P00AtanDown ^ 2)) * q11EdgeS004G000082P00AtanH1)) = N3.frac (8946145702045673404845658717188551320970288576819235258043285895005536217423318131953697616165326180072298581880634931456133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946145702045673404845658717188551320970288576819235258043285895005536217423318131953697616165326180072298581880634931456133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946145702045673404845658717188551320970288576819235258043285895005536217423318131953697616165326180072298581880634931456133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082P00AtanDown ^ 2)) * q11EdgeS004G000082P00AtanH1)) = q11EdgeS004G000082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P00AtanDown ^ 2) 0 5 q11EdgeS004G000082P00AtanH1 q11EdgeS004G000082P00AtanH0 q11EdgeS004G000082P00AtanH1_exact hBridge33
theorem q11EdgeS004G000082P00AtanP0_exact : (q11EdgeS004G000082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G000082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G000082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_427e411bc6d809ae : q11EdgeS004G000082P00AtanP1 = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P00AtanP1_exact : (q11EdgeS004G000082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G000082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G000082P00AtanP1 = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_427e411bc6d809ae
  have hBridge2 : q11EdgeS004G000082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082P00AtanDown = N3.frac (23396762143) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23396762143 : Int) * (23396762143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (547408478776117952449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P00AtanDown ^ 2) = (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) := pow_two q11EdgeS004G000082P00AtanDown
  have hBridge10 : (q11EdgeS004G000082P00AtanDown ^ 2) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (547408478776117952449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (547408478776117952449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P00AtanP0 * (q11EdgeS004G000082P00AtanDown ^ 2)) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (547408478776117952449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (547408478776117952449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P00AtanP0 * (q11EdgeS004G000082P00AtanDown ^ 2)) = q11EdgeS004G000082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P00AtanDown ^ 2) 0 q11EdgeS004G000082P00AtanP0 q11EdgeS004G000082P00AtanP1 q11EdgeS004G000082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3beff17b954e9f19 : q11EdgeS004G000082P00AtanP2 = N3.frac (299656042635983578799526001357628225097601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P00AtanP2_exact : (q11EdgeS004G000082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G000082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G000082P00AtanP2 = N3.frac (299656042635983578799526001357628225097601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3beff17b954e9f19
  have hBridge2 : q11EdgeS004G000082P00AtanP1 = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_427e411bc6d809ae
  have hBridge3 : q11EdgeS004G000082P00AtanDown = N3.frac (23396762143) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23396762143 : Int) * (23396762143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (547408478776117952449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P00AtanDown ^ 2) = (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) := pow_two q11EdgeS004G000082P00AtanDown
  have hBridge10 : (q11EdgeS004G000082P00AtanDown ^ 2) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (547408478776117952449 : Int) * (547408478776117952449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (299656042635983578799526001357628225097601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P00AtanP1 * (q11EdgeS004G000082P00AtanDown ^ 2)) = N3.frac (299656042635983578799526001357628225097601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (299656042635983578799526001357628225097601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (299656042635983578799526001357628225097601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P00AtanP1 * (q11EdgeS004G000082P00AtanDown ^ 2)) = q11EdgeS004G000082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P00AtanDown ^ 2) 1 q11EdgeS004G000082P00AtanP1 q11EdgeS004G000082P00AtanP2 q11EdgeS004G000082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6782a2b06e9e453d : q11EdgeS004G000082P00AtanP3 = N3.frac (164034258455435313153251415351680566015937977110998161301974849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P00AtanP3_exact : (q11EdgeS004G000082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G000082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G000082P00AtanP3 = N3.frac (164034258455435313153251415351680566015937977110998161301974849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6782a2b06e9e453d
  have hBridge2 : q11EdgeS004G000082P00AtanP2 = N3.frac (299656042635983578799526001357628225097601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3beff17b954e9f19
  have hBridge3 : q11EdgeS004G000082P00AtanDown = N3.frac (23396762143) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23396762143 : Int) * (23396762143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (547408478776117952449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P00AtanDown ^ 2) = (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) := pow_two q11EdgeS004G000082P00AtanDown
  have hBridge10 : (q11EdgeS004G000082P00AtanDown ^ 2) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (299656042635983578799526001357628225097601 : Int) * (547408478776117952449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (164034258455435313153251415351680566015937977110998161301974849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P00AtanP2 * (q11EdgeS004G000082P00AtanDown ^ 2)) = N3.frac (164034258455435313153251415351680566015937977110998161301974849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164034258455435313153251415351680566015937977110998161301974849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (164034258455435313153251415351680566015937977110998161301974849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P00AtanP2 * (q11EdgeS004G000082P00AtanDown ^ 2)) = q11EdgeS004G000082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P00AtanDown ^ 2) 2 q11EdgeS004G000082P00AtanP2 q11EdgeS004G000082P00AtanP3 q11EdgeS004G000082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2a12c87dbe700b49 : q11EdgeS004G000082P00AtanP4 = N3.frac (89793743888258408404597258588479899614620697940125496834679471833662369785975955201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P00AtanP4_exact : (q11EdgeS004G000082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G000082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G000082P00AtanP4 = N3.frac (89793743888258408404597258588479899614620697940125496834679471833662369785975955201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a12c87dbe700b49
  have hBridge2 : q11EdgeS004G000082P00AtanP3 = N3.frac (164034258455435313153251415351680566015937977110998161301974849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6782a2b06e9e453d
  have hBridge3 : q11EdgeS004G000082P00AtanDown = N3.frac (23396762143) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23396762143 : Int) * (23396762143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (547408478776117952449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P00AtanDown ^ 2) = (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) := pow_two q11EdgeS004G000082P00AtanDown
  have hBridge10 : (q11EdgeS004G000082P00AtanDown ^ 2) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (164034258455435313153251415351680566015937977110998161301974849 : Int) * (547408478776117952449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (89793743888258408404597258588479899614620697940125496834679471833662369785975955201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P00AtanP3 * (q11EdgeS004G000082P00AtanDown ^ 2)) = N3.frac (89793743888258408404597258588479899614620697940125496834679471833662369785975955201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89793743888258408404597258588479899614620697940125496834679471833662369785975955201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (89793743888258408404597258588479899614620697940125496834679471833662369785975955201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P00AtanP3 * (q11EdgeS004G000082P00AtanDown ^ 2)) = q11EdgeS004G000082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P00AtanDown ^ 2) 3 q11EdgeS004G000082P00AtanP3 q11EdgeS004G000082P00AtanP4 q11EdgeS004G000082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_32e58f6f5e8de3ef : q11EdgeS004G000082P00AtanP5 = N3.frac (49153856745483874064748017310475847275801902394994313620331219895739249345169089332248334783747072237249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P00AtanP5_exact : (q11EdgeS004G000082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G000082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G000082P00AtanP5 = N3.frac (49153856745483874064748017310475847275801902394994313620331219895739249345169089332248334783747072237249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_32e58f6f5e8de3ef
  have hBridge2 : q11EdgeS004G000082P00AtanP4 = N3.frac (89793743888258408404597258588479899614620697940125496834679471833662369785975955201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a12c87dbe700b49
  have hBridge3 : q11EdgeS004G000082P00AtanDown = N3.frac (23396762143) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23396762143 : Int) * (23396762143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (547408478776117952449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P00AtanDown ^ 2) = (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) := pow_two q11EdgeS004G000082P00AtanDown
  have hBridge10 : (q11EdgeS004G000082P00AtanDown ^ 2) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89793743888258408404597258588479899614620697940125496834679471833662369785975955201 : Int) * (547408478776117952449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (49153856745483874064748017310475847275801902394994313620331219895739249345169089332248334783747072237249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P00AtanP4 * (q11EdgeS004G000082P00AtanDown ^ 2)) = N3.frac (49153856745483874064748017310475847275801902394994313620331219895739249345169089332248334783747072237249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49153856745483874064748017310475847275801902394994313620331219895739249345169089332248334783747072237249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (49153856745483874064748017310475847275801902394994313620331219895739249345169089332248334783747072237249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P00AtanP4 * (q11EdgeS004G000082P00AtanDown ^ 2)) = q11EdgeS004G000082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P00AtanDown ^ 2) 4 q11EdgeS004G000082P00AtanP4 q11EdgeS004G000082P00AtanP5 q11EdgeS004G000082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_93e75e3333d46968 : q11EdgeS004G000082P00AtanP6 = N3.frac (26907237947024551527603796876325643059146088125112199108902118853019559931573025304988994924235990208300172905694187428572801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G000082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P00AtanP6_exact : (q11EdgeS004G000082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G000082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G000082P00AtanP6 = N3.frac (26907237947024551527603796876325643059146088125112199108902118853019559931573025304988994924235990208300172905694187428572801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_93e75e3333d46968
  have hBridge2 : q11EdgeS004G000082P00AtanP5 = N3.frac (49153856745483874064748017310475847275801902394994313620331219895739249345169089332248334783747072237249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_32e58f6f5e8de3ef
  have hBridge3 : q11EdgeS004G000082P00AtanDown = N3.frac (23396762143) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23396762143 : Int) * (23396762143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (547408478776117952449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P00AtanDown ^ 2) = (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanDown) := pow_two q11EdgeS004G000082P00AtanDown
  have hBridge10 : (q11EdgeS004G000082P00AtanDown ^ 2) = N3.frac (547408478776117952449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49153856745483874064748017310475847275801902394994313620331219895739249345169089332248334783747072237249 : Int) * (547408478776117952449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (26907237947024551527603796876325643059146088125112199108902118853019559931573025304988994924235990208300172905694187428572801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P00AtanP5 * (q11EdgeS004G000082P00AtanDown ^ 2)) = N3.frac (26907237947024551527603796876325643059146088125112199108902118853019559931573025304988994924235990208300172905694187428572801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26907237947024551527603796876325643059146088125112199108902118853019559931573025304988994924235990208300172905694187428572801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (26907237947024551527603796876325643059146088125112199108902118853019559931573025304988994924235990208300172905694187428572801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P00AtanP5 * (q11EdgeS004G000082P00AtanDown ^ 2)) = q11EdgeS004G000082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P00AtanDown ^ 2) 5 q11EdgeS004G000082P00AtanP5 q11EdgeS004G000082P00AtanP6 q11EdgeS004G000082P00AtanP5_exact hBridge19
def q11EdgeS004G000082P00AtanSeries : QI := ⟨((3289536672937387441619648735371466956915601756505237087736046430433141031628559908496807643737601687048702602176778381743756113727526965393037368722111405087977 : Rat) / (45045 * 2 ^ 520)), ((3289536673078006605072995333200020449003676004554098097859561930062138273822713549712646591419766519143445128507814423374622350912707098967309281418540214788887 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G000082P00AtanShifted : QI := ⟨((3925922110198185270437167558314035211982124873042175878780302218732044942789115068151001856137991541359561040033822746151258425103193370602909914190064372305646585626997034649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3925922110211595758924656439275371043309509246663494921710468197423522950521537634348859878863889544838813209198922010492595490755259543090603135534618896338377393608905191783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G000082P00AtanPositive : QI := ⟨((19235450868248901171048312188590027413619923567268431636177314129249094203663164018259746068835997806647863616798931083917633724704472552316500636443996047805107526123240820377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19235450868262311659609526009517704100214680005836550281013279428422577138116724014295549264991420092789474236618440524638401635699801696503498953449105275602881925867780698471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G000082P00AtanValue : QI := ⟨((717179352903 : Rat) / 549755813888), ((89647419113 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_0461a69db34716b8 : q11EdgeS004G000082P00AtanSeries.lo = N3.frac (3289536672937387441619648735371466956915601756505237087736046430433141031628559908496807643737601687048702602176778381743756113727526965393037368722111405087977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3389c79fcc857dcf : q11EdgeS004G000082P00AtanSeries.hi = N3.frac (3289536673078006605072995333200020449003676004554098097859561930062138273822713549712646591419766519143445128507814423374622350912707098967309281418540214788887) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P00AtanSeries_exact : atser q11EdgeS004G000082P00AtanRatio = q11EdgeS004G000082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G000082P00AtanRatio q11EdgeS004G000082P00AtanDown q11EdgeS004G000082P00AtanUp q11EdgeS004G000082P00AtanH0 q11EdgeS004G000082P00AtanP6 q11EdgeS004G000082P00AtanSeries
    q11EdgeS004G000082P00AtanDown_exact q11EdgeS004G000082P00AtanUp_exact q11EdgeS004G000082P00AtanH0_exact q11EdgeS004G000082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P00AtanDown = N3.frac (23396762143) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G000082P00AtanUp = N3.frac (731148817) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G000082P00AtanH0 = N3.frac (8946145702045673404845658717188551320970288576819235258043285895005536217423318131953697616165326180072298581880634931456133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c8628094cb8cba8
  have hBridge7 : q11EdgeS004G000082P00AtanP6 = N3.frac (26907237947024551527603796876325643059146088125112199108902118853019559931573025304988994924235990208300172905694187428572801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_93e75e3333d46968
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (23396762143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23396762143 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G000082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23396762143 : Int) * (8946145702045673404845658717188551320970288576819235258043285895005536217423318131953697616165326180072298581880634931456133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (209310843087384369175434820632215040939490289801909630839597987683591402547225306675139751014766248399162356463537425109096252439573019 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanH0) = N3.frac (209310843087384369175434820632215040939490289801909630839597987683591402547225306675139751014766248399162356463537425109096252439573019) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23396762143 : Int) * (26907237947024551527603796876325643059146088125112199108902118853019559931573025304988994924235990208300172905694187428572801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (629542246171637066672593334259077458466359904552166947738639428672814621045547428895747545474983768903676169820300073563978626956272543 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanP6) = N3.frac (629542246171637066672593334259077458466359904552166947738639428672814621045547428895747545474983768903676169820300073563978626956272543) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (629542246171637066672593334259077458466359904552166947738639428672814621045547428895747545474983768903676169820300073563978626956272543 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (629542246171637066672593334259077458466359904552166947738639428672814621045547428895747545474983768903676169820300073563978626956272543 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanP6) / (13 : Rat)) = N3.frac (629542246171637066672593334259077458466359904552166947738639428672814621045547428895747545474983768903676169820300073563978626956272543) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((209310843087384369175434820632215040939490289801909630839597987683591402547225306675139751014766248399162356463537425109096252439573019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (629542246171637066672593334259077458466359904552166947738639428672814621045547428895747545474983768903676169820300073563978626956272543 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3289536672937387441619648735371466956915601756505237087736046430433141031628559908496807643737601687048702602176778381743756113727526965393037368722111405087977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanH0) - ((q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanP6) / (13 : Rat))) = N3.frac (3289536672937387441619648735371466956915601756505237087736046430433141031628559908496807643737601687048702602176778381743756113727526965393037368722111405087977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((209310843087384369175434820632215040939490289801909630839597987683591402547225306675139751014766248399162356463537425109096252439573019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (629542246171637066672593334259077458466359904552166947738639428672814621045547428895747545474983768903676169820300073563978626956272543 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3289536672937387441624011463137436401787642828311652494523218304571687548576388679737510249061447330730950132666920019262258589584381644902835740606918373810967 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanH0) + ((q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanP6) / (13 : Rat))) = N3.frac (3289536672937387441624011463137436401787642828311652494523218304571687548576388679737510249061447330730950132666920019262258589584381644902835740606918373810967) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((731148817 : Int) * 1099511627776 - (23396762143 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G000082P00AtanUp - q11EdgeS004G000082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3289536672937387441624011463137436401787642828311652494523218304571687548576388679737510249061447330730950132666920019262258589584381644902835740606918373810967 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3289536673078006605072995333200020449003676004554098097859561930062138273822713549712646591419766519143445128507814423374622350912707098967309281418540214788887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanH0) + ((q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G000082P00AtanUp - q11EdgeS004G000082P00AtanDown)) = N3.frac (3289536673078006605072995333200020449003676004554098097859561930062138273822713549712646591419766519143445128507814423374622350912707098967309281418540214788887) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G000082P00AtanSeries.lo = N3.frac (3289536672937387441619648735371466956915601756505237087736046430433141031628559908496807643737601687048702602176778381743756113727526965393037368722111405087977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0461a69db34716b8
  have hBridge52 : q11EdgeS004G000082P00AtanSeries.hi = N3.frac (3289536673078006605072995333200020449003676004554098097859561930062138273822713549712646591419766519143445128507814423374622350912707098967309281418540214788887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3389c79fcc857dcf
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3289536672937387441619648735371466956915601756505237087736046430433141031628559908496807643737601687048702602176778381743756113727526965393037368722111405087977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3289536672937387441619648735371466956915601756505237087736046430433141031628559908496807643737601687048702602176778381743756113727526965393037368722111405087977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanH0) - ((q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanP6) / (13 : Rat))) = q11EdgeS004G000082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3289536673078006605072995333200020449003676004554098097859561930062138273822713549712646591419766519143445128507814423374622350912707098967309281418540214788887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3289536673078006605072995333200020449003676004554098097859561930062138273822713549712646591419766519143445128507814423374622350912707098967309281418540214788887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanH0) + ((q11EdgeS004G000082P00AtanDown * q11EdgeS004G000082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G000082P00AtanUp - q11EdgeS004G000082P00AtanDown)) = q11EdgeS004G000082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8401b77db862e2d3 : q11EdgeS004G000082P00AtanShifted.lo = N3.frac (3925922110198185270437167558314035211982124873042175878780302218732044942789115068151001856137991541359561040033822746151258425103193370602909914190064372305646585626997034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_75b0697ca5de0a99 : q11EdgeS004G000082P00AtanShifted.hi = N3.frac (3925922110211595758924656439275371043309509246663494921710468197423522950521537634348859878863889544838813209198922010492595490755259543090603135534618896338377393608905191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P00AtanShifted_exact : atanS q11EdgeS004G000082P00AtanReduced = q11EdgeS004G000082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G000082P00AtanReduced q11EdgeS004G000082P00AtanRatio q11EdgeS004G000082P00AtanIndex q11EdgeS004G000082P00AtanSeries q11EdgeS004G000082P00AtanShifted
    q11EdgeS004G000082P00AtanIndex_exact q11EdgeS004G000082P00AtanRatio_exact q11EdgeS004G000082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G000082P00AtanSeries.lo = N3.frac (3289536672937387441619648735371466956915601756505237087736046430433141031628559908496807643737601687048702602176778381743756113727526965393037368722111405087977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0461a69db34716b8
  have hBridge9 : q11EdgeS004G000082P00AtanSeries.hi = N3.frac (3289536673078006605072995333200020449003676004554098097859561930062138273822713549712646591419766519143445128507814423374622350912707098967309281418540214788887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3389c79fcc857dcf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3289536672937387441619648735371466956915601756505237087736046430433141031628559908496807643737601687048702602176778381743756113727526965393037368722111405087977 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3925922110198185270437167558314035211982124873042175878780302218732044942789115068151001856137991541359561040033822746151258425103193370602909914190064372305646585626997034649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G000082P00AtanSeries.lo) = N3.frac (3925922110198185270437167558314035211982124873042175878780302218732044942789115068151001856137991541359561040033822746151258425103193370602909914190064372305646585626997034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3289536673078006605072995333200020449003676004554098097859561930062138273822713549712646591419766519143445128507814423374622350912707098967309281418540214788887 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3925922110211595758924656439275371043309509246663494921710468197423522950521537634348859878863889544838813209198922010492595490755259543090603135534618896338377393608905191783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G000082P00AtanSeries.hi) = N3.frac (3925922110211595758924656439275371043309509246663494921710468197423522950521537634348859878863889544838813209198922010492595490755259543090603135534618896338377393608905191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G000082P00AtanShifted.lo = N3.frac (3925922110198185270437167558314035211982124873042175878780302218732044942789115068151001856137991541359561040033822746151258425103193370602909914190064372305646585626997034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8401b77db862e2d3
  have hBridge21 : q11EdgeS004G000082P00AtanShifted.hi = N3.frac (3925922110211595758924656439275371043309509246663494921710468197423522950521537634348859878863889544838813209198922010492595490755259543090603135534618896338377393608905191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75b0697ca5de0a99
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3925922110198185270437167558314035211982124873042175878780302218732044942789115068151001856137991541359561040033822746151258425103193370602909914190064372305646585626997034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3925922110198185270437167558314035211982124873042175878780302218732044942789115068151001856137991541359561040033822746151258425103193370602909914190064372305646585626997034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G000082P00AtanSeries.lo) = q11EdgeS004G000082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3925922110211595758924656439275371043309509246663494921710468197423522950521537634348859878863889544838813209198922010492595490755259543090603135534618896338377393608905191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3925922110211595758924656439275371043309509246663494921710468197423522950521537634348859878863889544838813209198922010492595490755259543090603135534618896338377393608905191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G000082P00AtanSeries.hi) = q11EdgeS004G000082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G000082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_260322791b413d7c : q11EdgeS004G000082P00AtanPositive.lo = N3.frac (19235450868248901171048312188590027413619923567268431636177314129249094203663164018259746068835997806647863616798931083917633724704472552316500636443996047805107526123240820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b33683ecb365f55 : q11EdgeS004G000082P00AtanPositive.hi = N3.frac (19235450868262311659609526009517704100214680005836550281013279428422577138116724014295549264991420092789474236618440524638401635699801696503498953449105275602881925867780698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P00AtanPositive_exact : atanP q11EdgeS004G000082P00AtanMagnitude = q11EdgeS004G000082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G000082P00AtanMagnitude q11EdgeS004G000082P00AtanReduced q11EdgeS004G000082P00AtanShifted q11EdgeS004G000082P00AtanPositive
    q11EdgeS004G000082P00AtanReduced_exact q11EdgeS004G000082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P00AtanMagnitude = N3.frac (426126302077819161831) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (1 : Int) * 116217470230000000000 < (426126302077819161831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309908831847819161830 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G000082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G000082P00AtanShifted.lo = N3.frac (3925922110198185270437167558314035211982124873042175878780302218732044942789115068151001856137991541359561040033822746151258425103193370602909914190064372305646585626997034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8401b77db862e2d3
  have hBridge24 : q11EdgeS004G000082P00AtanShifted.hi = N3.frac (3925922110211595758924656439275371043309509246663494921710468197423522950521537634348859878863889544838813209198922010492595490755259543090603135534618896338377393608905191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75b0697ca5de0a99
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3925922110211595758924656439275371043309509246663494921710468197423522950521537634348859878863889544838813209198922010492595490755259543090603135534618896338377393608905191783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19235450868248901171048312188590027413619923567268431636177314129249094203663164018259746068835997806647863616798931083917633724704472552316500636443996047805107526123240820377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082P00AtanShifted.hi) = N3.frac (19235450868248901171048312188590027413619923567268431636177314129249094203663164018259746068835997806647863616798931083917633724704472552316500636443996047805107526123240820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3925922110198185270437167558314035211982124873042175878780302218732044942789115068151001856137991541359561040033822746151258425103193370602909914190064372305646585626997034649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19235450868262311659609526009517704100214680005836550281013279428422577138116724014295549264991420092789474236618440524638401635699801696503498953449105275602881925867780698471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082P00AtanShifted.lo) = N3.frac (19235450868262311659609526009517704100214680005836550281013279428422577138116724014295549264991420092789474236618440524638401635699801696503498953449105275602881925867780698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G000082P00AtanPositive.lo = N3.frac (19235450868248901171048312188590027413619923567268431636177314129249094203663164018259746068835997806647863616798931083917633724704472552316500636443996047805107526123240820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_260322791b413d7c
  have hBridge46 : q11EdgeS004G000082P00AtanPositive.hi = N3.frac (19235450868262311659609526009517704100214680005836550281013279428422577138116724014295549264991420092789474236618440524638401635699801696503498953449105275602881925867780698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b33683ecb365f55
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19235450868248901171048312188590027413619923567268431636177314129249094203663164018259746068835997806647863616798931083917633724704472552316500636443996047805107526123240820377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19235450868248901171048312188590027413619923567268431636177314129249094203663164018259746068835997806647863616798931083917633724704472552316500636443996047805107526123240820377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082P00AtanShifted.hi) = q11EdgeS004G000082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19235450868262311659609526009517704100214680005836550281013279428422577138116724014295549264991420092789474236618440524638401635699801696503498953449105275602881925867780698471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19235450868262311659609526009517704100214680005836550281013279428422577138116724014295549264991420092789474236618440524638401635699801696503498953449105275602881925867780698471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082P00AtanShifted.lo) = q11EdgeS004G000082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G000082P00AtanValue_exact : atanI q11EdgeS004G000082P00AtanArgument = q11EdgeS004G000082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G000082P00AtanArgument q11EdgeS004G000082P00AtanMagnitude q11EdgeS004G000082P00AtanPositive q11EdgeS004G000082P00AtanValue
    q11EdgeS004G000082P00AtanMagnitude_exact q11EdgeS004G000082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P00AtanArgument = N3.frac (426126302077819161831) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (0 : Int) * 116217470230000000000 ≤ (426126302077819161831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 426126302077819161831 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G000082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082P00AtanPositive.lo = N3.frac (19235450868248901171048312188590027413619923567268431636177314129249094203663164018259746068835997806647863616798931083917633724704472552316500636443996047805107526123240820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_260322791b413d7c
  have hBridge10 : q11EdgeS004G000082P00AtanPositive.hi = N3.frac (19235450868262311659609526009517704100214680005836550281013279428422577138116724014295549264991420092789474236618440524638401635699801696503498953449105275602881925867780698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b33683ecb365f55
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1434358705806 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19235450868248901171048312188590027413619923567268431636177314129249094203663164018259746068835997806647863616798931083917633724704472552316500636443996047805107526123240820377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4478968748491703660191089622040503527454941462583483090322166291918205761048116456866022397234614251595833027749191517114165246300577556230557026679709302472957197164899991552 rfl
  have hInt13 : (19235450868248901171048312188590027413619923567268431636177314129249094203663164018259746068835997806647863616798931083917633724704472552316500636443996047805107526123240820377 : Int) * 1099511627776 < ((1434358705806 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10266019244776467393283323367319416853704922633817502253905319675670828924856740075605667733647421024290336040903402822746853885810363196778161325846634889527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G000082P00AtanPositive.lo) = N3.frac (1434358705806) 1099511627776 := root129_rdn_cert (1434358705806 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1434358705808 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19235450868262311659609526009517704100214680005836550281013279428422577138116724014295549264991420092789474236618440524638401635699801696503498953449105275602881925867780698471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4478968862435169073295044680327433382583755207669920348581729000720035394545339304826115190582118019826776447787501684434581772129164468881947038762683123613317128443444330495 rfl
  have hInt17 : (19235450868262311659609526009517704100214680005836550281013279428422577138116724014295549264991420092789474236618440524638401635699801696503498953449105275602881925867780698471 : Int) * 1099511627776 ≤ (1434358705808 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10266019130833001980179368309032486998576108888731064995645756966868999291359517227645574940299917256059392620865092655426437359981776284126771313763661068386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G000082P00AtanPositive.hi) = N3.frac (1434358705808) 1099511627776 := root129_rup_cert (1434358705808 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G000082P00AtanValue.lo = N3.frac (717179352903) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G000082P00AtanValue.hi = N3.frac (89647419113) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1434358705806 : Int) * 549755813888 = (717179352903 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G000082P00AtanPositive.lo) = q11EdgeS004G000082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1434358705808 : Int) * 68719476736 = (89647419113 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G000082P00AtanPositive.hi) = q11EdgeS004G000082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G000082P00 : EV := ⟨⟨((188571764727 : Rat) / 1099511627776), ((188571764731 : Rat) / 1099511627776)⟩, ⟨((1605045385405 : Rat) / 2199023255552), ((1605045385407 : Rat) / 2199023255552)⟩, ⟨((717179352903 : Rat) / 549755813888), ((89647419113 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G000082P00AtU_exact : edge q11EdgeS004G000082P00U q11EdgeS004G000082Y = q11EdgeS004G000082P00 := by
  refine q11Edge082_exact q11EdgeS004G000082P00U q11EdgeS004G000082Y q11EdgeS004G000082P00LogArgument q11EdgeS004G000082P00AtanArgument q11EdgeS004G000082P00LogValue q11EdgeS004G000082P00AtanValue q11EdgeS004G000082P00
    q11EdgeS004G000082P00LogArgument_exact q11EdgeS004G000082P00AtanArgument_exact q11EdgeS004G000082P00LogValue_exact q11EdgeS004G000082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P00U = N3.frac (426126302077819161831) (212877805902500845000) := rfl
  have hBridge5 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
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
  have hInt17 : 0 < (212877805902500845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212877805902500844999 rfl
  have hInt18 : (0 : Int) * 212877805902500845000 ≤ (426126302077819161831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 426126302077819161831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G000082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42575561180500169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42575561180500168 rfl
  have hInt22 : (0 : Int) * 42575561180500169 ≤ (23243494046000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23243494046000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G000082P00LogValue.lo = N3.frac (1605045385405) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G000082P00LogValue.hi = N3.frac (1605045385407) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1605045385405 : Int) * (2199023255552 : Int) = (1605045385405 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P00LogValue.lo) = N3.frac (1605045385405) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1605045385407 : Int) * (2199023255552 : Int) = (1605045385407 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P00LogValue.hi) = N3.frac (1605045385407) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G000082P00AtanValue.lo = N3.frac (717179352903) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G000082P00AtanValue.hi = N3.frac (89647419113) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1605045385405 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-593977870147 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P00LogValue.lo) - (1 : Rat)) = N3.frac (-593977870147) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (426126302077819161831 : Int) * (-593977870147 : Int) * (468123245770484169670330941440000 : Int) = (-253109593321800166395002096759157 : Int) * 212877805902500845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P00LogValue.lo) - (1 : Rat))) = N3.frac (-253109593321800166395002096759157) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (182860642879095378777473024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23243494046000000 : Int) * (717179352903 : Int) * (182860642879095378777473024 : Int) = (130232453274336041527640625 : Int) * 42575561180500169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G000082Y * q11EdgeS004G000082P00AtanValue.lo) = N3.frac (130232453274336041527640625) (182860642879095378777473024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (182860642879095378777473024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-253109593321800166395002096759157 : Int) * 182860642879095378777473024 + (130232453274336041527640625 : Int) * 468123245770484169670330941440000) * (468123245770484169670330941440000 : Int) = (80285487060500099915757903240843 : Int) * 468123245770484169670330941440000 * 182860642879095378777473024 := rfl
  have hBridge57 : ((q11EdgeS004G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P00AtanValue.lo)) = N3.frac (80285487060500099915757903240843) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1605045385407 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-593977870145 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P00LogValue.hi) - (1 : Rat)) = N3.frac (-593977870145) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (93624649154096833934066188288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (426126302077819161831 : Int) * (-593977870145 : Int) * (93624649154096833934066188288000 : Int) = (-50621918664189582758169291687099 : Int) * 212877805902500845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P00LogValue.hi) - (1 : Rat))) = N3.frac (-50621918664189582758169291687099) (93624649154096833934066188288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (22857580359886922347184128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23243494046000000 : Int) * (89647419113 : Int) * (22857580359886922347184128 : Int) = (16279056659314703915609375 : Int) * 42575561180500169 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G000082Y * q11EdgeS004G000082P00AtanValue.hi) = N3.frac (16279056659314703915609375) (22857580359886922347184128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (93624649154096833934066188288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (22857580359886922347184128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (93624649154096833934066188288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-50621918664189582758169291687099 : Int) * 22857580359886922347184128 + (16279056659314703915609375 : Int) * 93624649154096833934066188288000) * (93624649154096833934066188288000 : Int) = (16057097412363444480166708312901 : Int) * 93624649154096833934066188288000 * 22857580359886922347184128 := rfl
  have hBridge77 : ((q11EdgeS004G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P00AtanValue.hi)) = N3.frac (16057097412363444480166708312901) (93624649154096833934066188288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (468123245770484169670330941440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (188571764727 : Int) * 468123245770484169670330941440000 ≤ (80285487060500099915757903240843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8111567034017223623898109575168 rfl
  have hInt80 : (80285487060500099915757903240843 : Int) * 1099511627776 < ((188571764727 : Int)+1) * 468123245770484169670330941440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 460011678736466946046432831864831 rfl
  have hBridge81 : (rdn ((q11EdgeS004G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P00AtanValue.lo))) = N3.frac (188571764727) 1099511627776 := root129_rdn_cert (188571764727 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (93624649154096833934066188288000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((188571764731 : Int)-1) * 93624649154096833934066188288000 < (16057097412363444480166708312901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10386663453690014868951768498175 rfl
  have hInt84 : (16057097412363444480166708312901 : Int) * 1099511627776 ≤ (188571764731 : Int) * 93624649154096833934066188288000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83237985700406819065114419789824 rfl
  have hBridge85 : (rup ((q11EdgeS004G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P00AtanValue.hi))) = N3.frac (188571764731) 1099511627776 := root129_rup_cert (188571764731 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G000082P00.g.lo = N3.frac (188571764727) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (188571764727 : Int) * 1099511627776 = (188571764727 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P00AtanValue.lo))) = q11EdgeS004G000082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G000082P00.g.hi = N3.frac (188571764731) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (188571764731 : Int) * 1099511627776 = (188571764731 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P00AtanValue.hi))) = q11EdgeS004G000082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G000082P00.l.lo = N3.frac (1605045385405) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1605045385405 : Int) * 2199023255552 = (1605045385405 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P00LogValue.lo) = q11EdgeS004G000082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G000082P00.l.hi = N3.frac (1605045385407) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1605045385407 : Int) * 2199023255552 = (1605045385407 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P00LogValue.hi) = q11EdgeS004G000082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G000082P00.a.lo = N3.frac (717179352903) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (717179352903 : Int) * 549755813888 = (717179352903 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G000082P00AtanValue.lo = q11EdgeS004G000082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G000082P00.a.hi = N3.frac (89647419113) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (89647419113 : Int) * 68719476736 = (89647419113 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G000082P00AtanValue.hi = q11EdgeS004G000082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G000082P00_exact : edge (q11EdgeS004G000082X - pinnedEdge 0) q11EdgeS004G000082Y = q11EdgeS004G000082P00 := by
  rw [q11EdgeS004G000082P00U_exact]
  exact q11EdgeS004G000082P00AtU_exact

end Li2Lean.P0.Q11Data
end
