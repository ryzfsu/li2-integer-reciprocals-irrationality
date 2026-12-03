/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G003.Coordinates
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
def q11EdgeS004G003082P07U : Rat := ((29651400232167857323 : Rat) / 26869196806643775625)
def q11EdgeS004G003082P07LogArgument : Rat := ((1124261910071219657032880873952884726329 : Rat) / 721953737034156069570475754555344140625)
def q11EdgeS004G003082P07AtanArgument : Rat := ((29651400232167857323 : Rat) / 15654276551250000000)
theorem q11EdgeS004G003082P07U_exact : q11EdgeS004G003082X - pinnedEdge 7 = q11EdgeS004G003082P07U := by
  have hBridge1 : q11EdgeS004G003082X = N3.frac (479033973117136839209) (214953574453150205000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26869196806643775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479033973117136839209 : Int) * 32 - (36 : Int) * 214953574453150205000) * (26869196806643775625 : Int) = (29651400232167857323 : Int) * 214953574453150205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G003082X - pinnedEdge 7) = N3.frac (29651400232167857323) (26869196806643775625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G003082P07U = N3.frac (29651400232167857323) (26869196806643775625) := rfl
  have hInt9 : (26869196806643775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (26869196806643775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29651400232167857323 : Int) * 26869196806643775625 = (29651400232167857323 : Int) * 26869196806643775625 := rfl
  have hBridge12 : (q11EdgeS004G003082X - pinnedEdge 7) = q11EdgeS004G003082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G003082P07LogArgument_exact : q11EdgeS004G003082P07U ^ 2 + q11EdgeS004G003082Y ^ 2 = q11EdgeS004G003082P07LogArgument := by
  have hBridge1 : q11EdgeS004G003082P07U = N3.frac (29651400232167857323) (26869196806643775625) := rfl
  have hInt2 : (26869196806643775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (26869196806643775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (721953737034156069570475754555344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29651400232167857323 : Int) * (29651400232167857323 : Int) * (721953737034156069570475754555344140625 : Int) = (879205535728204063156318373952884726329 : Int) * 26869196806643775625 * 26869196806643775625 := rfl
  have hBridge6 : (q11EdgeS004G003082P07U * q11EdgeS004G003082P07U) = N3.frac (879205535728204063156318373952884726329) (721953737034156069570475754555344140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P07U ^ 2) = (q11EdgeS004G003082P07U * q11EdgeS004G003082P07U) := pow_two q11EdgeS004G003082P07U
  have hBridge8 : (q11EdgeS004G003082P07U ^ 2) = N3.frac (879205535728204063156318373952884726329) (721953737034156069570475754555344140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt10 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1848201566807439538100417931661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25046842482000000 : Int) * (25046842482000000 : Int) * (1848201566807439538100417931661681 : Int) = (627344318318119920324000000000000 : Int) * 42990714890630041 * 42990714890630041 := rfl
  have hBridge14 : (q11EdgeS004G003082Y * q11EdgeS004G003082Y) = N3.frac (627344318318119920324000000000000) (1848201566807439538100417931661681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G003082Y ^ 2) = (q11EdgeS004G003082Y * q11EdgeS004G003082Y) := pow_two q11EdgeS004G003082Y
  have hBridge16 : (q11EdgeS004G003082Y ^ 2) = N3.frac (627344318318119920324000000000000) (1848201566807439538100417931661681) := hBridge15.trans hBridge14
  have hInt17 : (721953737034156069570475754555344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1848201566807439538100417931661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (721953737034156069570475754555344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((879205535728204063156318373952884726329 : Int) * 1848201566807439538100417931661681 + (627344318318119920324000000000000 : Int) * 721953737034156069570475754555344140625) * (721953737034156069570475754555344140625 : Int) = (1124261910071219657032880873952884726329 : Int) * 721953737034156069570475754555344140625 * 1848201566807439538100417931661681 := rfl
  have hBridge21 : ((q11EdgeS004G003082P07U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = N3.frac (1124261910071219657032880873952884726329) (721953737034156069570475754555344140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G003082P07LogArgument = N3.frac (1124261910071219657032880873952884726329) (721953737034156069570475754555344140625) := rfl
  have hInt23 : (721953737034156069570475754555344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (721953737034156069570475754555344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1124261910071219657032880873952884726329 : Int) * 721953737034156069570475754555344140625 = (1124261910071219657032880873952884726329 : Int) * 721953737034156069570475754555344140625 := rfl
  have hBridge26 : ((q11EdgeS004G003082P07U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = q11EdgeS004G003082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G003082P07AtanArgument_exact : q11EdgeS004G003082P07U / q11EdgeS004G003082Y = q11EdgeS004G003082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G003082P07U = N3.frac (29651400232167857323) (26869196806643775625) := rfl
  have hBridge2 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt3 : (26869196806643775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15654276551250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25046842482000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29651400232167857323 : Int) * 42990714890630041 * (15654276551250000000 : Int) = (29651400232167857323 : Int) * 26869196806643775625 * (25046842482000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G003082P07U / q11EdgeS004G003082Y) = N3.frac (29651400232167857323) (15654276551250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G003082P07AtanArgument = N3.frac (29651400232167857323) (15654276551250000000) := rfl
  have hInt10 : (15654276551250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15654276551250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29651400232167857323 : Int) * 15654276551250000000 = (29651400232167857323 : Int) * 15654276551250000000 := rfl
  have hBridge13 : (q11EdgeS004G003082P07U / q11EdgeS004G003082Y) = q11EdgeS004G003082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G003082P07LogK : Int := 1
def q11EdgeS004G003082P07LogDown : Rat := ((428053412351 : Rat) / 549755813888)
def q11EdgeS004G003082P07LogUp : Rat := ((856106824703 : Rat) / 1099511627776)
def q11EdgeS004G003082P07LogY : Rat := ((-121702401537 : Rat) / 977809226239)
theorem q11EdgeS004G003082P07LogK_exact : logRed q11EdgeS004G003082P07LogArgument = q11EdgeS004G003082P07LogK := by
  have hBridge1 : q11EdgeS004G003082P07LogArgument = N3.frac (1124261910071219657032880873952884726329) (721953737034156069570475754555344140625) := rfl
  have hInt2 : (721953737034156069570475754555344140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-88120828435384630811487909252021735981 : Int) * 1124261910071219657032880873952884726329 + (137226093323950296013125605474358434854 : Int) * 721953737034156069570475754555344140625 = 1 := rfl
  have hBridge4 : q11EdgeS004G003082P07LogArgument.num = (1124261910071219657032880873952884726329 : Int) ∧ q11EdgeS004G003082P07LogArgument.den = (721953737034156069570475754555344140625 : Nat) := N3.canonical hInt2 (-88120828435384630811487909252021735981) (137226093323950296013125605474358434854) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1124261910071219657032880873952884726329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1124261910071219657032880873952884726329 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1124261910071219657032880873952884726329 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 129 ≤ 721953737034156069570475754555344140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (721953737034156069570475754555344140625 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 721953737034156069570475754555344140625 = 129 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (721953737034156069570475754555344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (721953737034156069570475754555344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1124261910071219657032880873952884726329 : Int) * 1 * (721953737034156069570475754555344140625 : Int) = (1124261910071219657032880873952884726329 : Int) * 721953737034156069570475754555344140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G003082P07LogArgument / pow2z (0 : Int)) = N3.frac (1124261910071219657032880873952884726329) (721953737034156069570475754555344140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (721953737034156069570475754555344140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 721953737034156069570475754555344140624 rfl
  have hInt41 : (4 : Int) * 721953737034156069570475754555344140625 < (1124261910071219657032880873952884726329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 484970782077034692816739603637277616486 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G003082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 129 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G003082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G003082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1124261910071219657032880873952884726329 : Int) - (Nat.log2 721953737034156069570475754555344140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G003082P07LogArgument (0) he hBridge42
theorem q11EdgeS004G003082P07LogDown_exact : rdn (q11EdgeS004G003082P07LogArgument / pow2z q11EdgeS004G003082P07LogK) = q11EdgeS004G003082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G003082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G003082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P07LogArgument = N3.frac (1124261910071219657032880873952884726329) (721953737034156069570475754555344140625) := rfl
  have hInt10 : (721953737034156069570475754555344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1443907474068312139140951509110688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1124261910071219657032880873952884726329 : Int) * 1 * (1443907474068312139140951509110688281250 : Int) = (1124261910071219657032880873952884726329 : Int) * 721953737034156069570475754555344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P07LogArgument / pow2z q11EdgeS004G003082P07LogK) = N3.frac (1124261910071219657032880873952884726329) (1443907474068312139140951509110688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1443907474068312139140951509110688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (856106824702 : Int) * 1443907474068312139140951509110688281250 ≤ (1124261910071219657032880873952884726329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 853541917310089594927396666227651476804 rfl
  have hInt18 : (1124261910071219657032880873952884726329 : Int) * 1099511627776 < ((856106824702 : Int)+1) * 1443907474068312139140951509110688281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590365556758222544213554842883036804445 rfl
  have hBridge19 : (rdn (q11EdgeS004G003082P07LogArgument / pow2z q11EdgeS004G003082P07LogK)) = N3.frac (856106824702) 1099511627776 := root129_rdn_cert (856106824702 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082P07LogDown = N3.frac (428053412351) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (856106824702 : Int) * 549755813888 = (428053412351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G003082P07LogArgument / pow2z q11EdgeS004G003082P07LogK)) = q11EdgeS004G003082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082P07LogUp_exact : rup (q11EdgeS004G003082P07LogArgument / pow2z q11EdgeS004G003082P07LogK) = q11EdgeS004G003082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G003082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G003082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P07LogArgument = N3.frac (1124261910071219657032880873952884726329) (721953737034156069570475754555344140625) := rfl
  have hInt10 : (721953737034156069570475754555344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1443907474068312139140951509110688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1124261910071219657032880873952884726329 : Int) * 1 * (1443907474068312139140951509110688281250 : Int) = (1124261910071219657032880873952884726329 : Int) * 721953737034156069570475754555344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P07LogArgument / pow2z q11EdgeS004G003082P07LogK) = N3.frac (1124261910071219657032880873952884726329) (1443907474068312139140951509110688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1443907474068312139140951509110688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((856106824703 : Int)-1) * 1443907474068312139140951509110688281250 < (1124261910071219657032880873952884726329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 853541917310089594927396666227651476803 rfl
  have hInt18 : (1124261910071219657032880873952884726329 : Int) * 1099511627776 ≤ (856106824703 : Int) * 1443907474068312139140951509110688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 590365556758222544213554842883036804446 rfl
  have hBridge19 : (rup (q11EdgeS004G003082P07LogArgument / pow2z q11EdgeS004G003082P07LogK)) = N3.frac (856106824703) 1099511627776 := root129_rup_cert (856106824703 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082P07LogUp = N3.frac (856106824703) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (856106824703 : Int) * 1099511627776 = (856106824703 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G003082P07LogArgument / pow2z q11EdgeS004G003082P07LogK)) = q11EdgeS004G003082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082P07LogY_exact : logCoordinate q11EdgeS004G003082P07LogDown = q11EdgeS004G003082P07LogY := by
  have hBridge1 : q11EdgeS004G003082P07LogDown = N3.frac (428053412351) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((428053412351 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-121702401537 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G003082P07LogDown - (1 : Rat)) = N3.frac (-121702401537) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((428053412351 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (977809226239 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G003082P07LogDown + (1 : Rat)) = N3.frac (977809226239) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-121702401537 : Int) * 549755813888 * (977809226239 : Int) = (-121702401537 : Int) * 549755813888 * (977809226239 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G003082P07LogDown - (1 : Rat)) / (q11EdgeS004G003082P07LogDown + (1 : Rat))) = N3.frac (-121702401537) (977809226239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G003082P07LogDown = ((q11EdgeS004G003082P07LogDown - (1 : Rat)) / (q11EdgeS004G003082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G003082P07LogDown = N3.frac (-121702401537) (977809226239) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G003082P07LogY = N3.frac (-121702401537) (977809226239) := rfl
  have hInt23 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-121702401537 : Int) * 977809226239 = (-121702401537 : Int) * 977809226239 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G003082P07LogDown = q11EdgeS004G003082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G003082P07LogH0 : Rat := ((309214494188358119740052572517274537795598891096055472830932418401985161454263144764408562907424804659166104550912793534732 : Rat) / 307611124540773478191075225905065063740386618755770378635222066748184904465985609460258748519128125598593581318538612096385)
def q11EdgeS004G003082P07LogH1 : Rat := ((324755575807451657090504503476049809605278140525815220161649115169638191574776003419684576846601889 : Rat) / 965194926770181347979328023586146615944992374361303555092617439701892537652052687109631021359207555)
def q11EdgeS004G003082P07LogH2 : Rat := ((68053848894516905459262787344496501389890728056702610048364322030522623072 : Rat) / 336500345310139613380242397385863691783983963912081269832032349372467225985)
def q11EdgeS004G003082P07LogH3 : Rat := ((10178322630333291036522343462508253767154951909175 : Rat) / 70389397573452762050552965747105109377181634017357)
def q11EdgeS004G003082P07LogH4 : Rat := ((10650522982958089366597652 : Rat) / 94654977408893076722426979)
def q11EdgeS004G003082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082P07LogP1 : Rat := ((14811474539873179962369 : Rat) / 956110882918111886085121)
def q11EdgeS004G003082P07LogP2 : Rat := ((219379778045311428082949286492464728256092161 : Rat) / 914148020434451455201986568144222199703657584641)
def q11EdgeS004G003082P07LogP3 : Rat := ((3249337997081159431714457542061713245710688665709703143136975889409 : Rat) / 874026870935427567221408824378866731906451854317094207355928180188226561)
def q11EdgeS004G003082P07LogP4 : Rat := ((48127487015210106069453885626866906767293611138880478449607064386640788885177610925649921 : Rat) / 835666603264226275306777509598395338480512878234894852894041073334971894071041287540806079098881)
def q11EdgeS004G003082P07LogP5 : Rat := ((712839048593861549084061289145311486277504594947331866334715004122680308255645942823191886688801740275647822849 : Rat) / 798989933872138904392403184169000165559445763002000983468109264280999751859702881714957788361371754801541769658541849601)
def q11EdgeS004G003082P07LogP6 : Rat := ((10558197419275400859576014344684914833097099908278488906307318361967460403423353056546438652788702209751042585446337819253386598369281 : Rat) / 763922971117174558255509837042244492521779548070750585745623095042331711789251707324736763631965061690496629599150681645366928604207198265886721)
theorem q11EdgeS004G003082P07LogH6_exact : hsum (q11EdgeS004G003082P07LogY ^ 2) 6 0 = q11EdgeS004G003082P07LogH6 := by
  have hBridge1 : q11EdgeS004G003082P07LogY = N3.frac (-121702401537) (977809226239) := rfl
  have hInt2 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121702401537 : Int) * (-121702401537 : Int) * (956110882918111886085121 : Int) = (14811474539873179962369 : Int) * 977809226239 * 977809226239 := rfl
  have hBridge6 : (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) = N3.frac (14811474539873179962369) (956110882918111886085121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P07LogY ^ 2) = (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) := pow_two q11EdgeS004G003082P07LogY
  have hBridge8 : (q11EdgeS004G003082P07LogY ^ 2) = N3.frac (14811474539873179962369) (956110882918111886085121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G003082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G003082P07LogH5_exact : hsum (q11EdgeS004G003082P07LogY ^ 2) 5 1 = q11EdgeS004G003082P07LogH5 := by
  have hBridge1 : q11EdgeS004G003082P07LogY = N3.frac (-121702401537) (977809226239) := rfl
  have hInt2 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121702401537 : Int) * (-121702401537 : Int) * (956110882918111886085121 : Int) = (14811474539873179962369 : Int) * 977809226239 * 977809226239 := rfl
  have hBridge6 : (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) = N3.frac (14811474539873179962369) (956110882918111886085121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P07LogY ^ 2) = (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) := pow_two q11EdgeS004G003082P07LogY
  have hBridge8 : (q11EdgeS004G003082P07LogY ^ 2) = N3.frac (14811474539873179962369) (956110882918111886085121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14811474539873179962369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 956110882918111886085121 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G003082P07LogY ^ 2) * q11EdgeS004G003082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082P07LogY ^ 2) * q11EdgeS004G003082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082P07LogY ^ 2) * q11EdgeS004G003082P07LogH6)) = q11EdgeS004G003082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P07LogY ^ 2) 5 0 q11EdgeS004G003082P07LogH6 q11EdgeS004G003082P07LogH5 q11EdgeS004G003082P07LogH6_exact hBridge32
theorem q11EdgeS004G003082P07LogH4_exact : hsum (q11EdgeS004G003082P07LogY ^ 2) 4 2 = q11EdgeS004G003082P07LogH4 := by
  have hBridge1 : q11EdgeS004G003082P07LogY = N3.frac (-121702401537) (977809226239) := rfl
  have hInt2 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121702401537 : Int) * (-121702401537 : Int) * (956110882918111886085121 : Int) = (14811474539873179962369 : Int) * 977809226239 * 977809226239 := rfl
  have hBridge6 : (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) = N3.frac (14811474539873179962369) (956110882918111886085121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P07LogY ^ 2) = (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) := pow_two q11EdgeS004G003082P07LogY
  have hBridge8 : (q11EdgeS004G003082P07LogY ^ 2) = N3.frac (14811474539873179962369) (956110882918111886085121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P07LogH4 = N3.frac (10650522982958089366597652) (94654977408893076722426979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10517219712099230746936331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14811474539873179962369 : Int) * (1 : Int) * (10517219712099230746936331 : Int) = (14811474539873179962369 : Int) * 956110882918111886085121 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G003082P07LogY ^ 2) * q11EdgeS004G003082P07LogH5) = N3.frac (14811474539873179962369) (10517219712099230746936331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10517219712099230746936331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94654977408893076722426979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10517219712099230746936331 + (14811474539873179962369 : Int) * 9) * (94654977408893076722426979 : Int) = (10650522982958089366597652 : Int) * 9 * 10517219712099230746936331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082P07LogY ^ 2) * q11EdgeS004G003082P07LogH5)) = N3.frac (10650522982958089366597652) (94654977408893076722426979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94654977408893076722426979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94654977408893076722426979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10650522982958089366597652 : Int) * 94654977408893076722426979 = (10650522982958089366597652 : Int) * 94654977408893076722426979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082P07LogY ^ 2) * q11EdgeS004G003082P07LogH5)) = q11EdgeS004G003082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P07LogY ^ 2) 4 1 q11EdgeS004G003082P07LogH5 q11EdgeS004G003082P07LogH4 q11EdgeS004G003082P07LogH5_exact hBridge32
theorem q11EdgeS004G003082P07LogH3_exact : hsum (q11EdgeS004G003082P07LogY ^ 2) 3 3 = q11EdgeS004G003082P07LogH3 := by
  have hBridge1 : q11EdgeS004G003082P07LogY = N3.frac (-121702401537) (977809226239) := rfl
  have hInt2 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121702401537 : Int) * (-121702401537 : Int) * (956110882918111886085121 : Int) = (14811474539873179962369 : Int) * 977809226239 * 977809226239 := rfl
  have hBridge6 : (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) = N3.frac (14811474539873179962369) (956110882918111886085121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P07LogY ^ 2) = (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) := pow_two q11EdgeS004G003082P07LogY
  have hBridge8 : (q11EdgeS004G003082P07LogY ^ 2) = N3.frac (14811474539873179962369) (956110882918111886085121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P07LogH3 = N3.frac (10178322630333291036522343462508253767154951909175) (70389397573452762050552965747105109377181634017357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P07LogH4 = N3.frac (10650522982958089366597652) (94654977408893076722426979) := rfl
  have hInt19 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94654977408893076722426979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10055628224778966007221852249586444196740233431051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14811474539873179962369 : Int) * (10650522982958089366597652 : Int) * (10055628224778966007221852249586444196740233431051 : Int) = (17527772222046432757213030417401367202102639732 : Int) * 956110882918111886085121 * 94654977408893076722426979 := rfl
  have hBridge23 : ((q11EdgeS004G003082P07LogY ^ 2) * q11EdgeS004G003082P07LogH4) = N3.frac (17527772222046432757213030417401367202102639732) (10055628224778966007221852249586444196740233431051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10055628224778966007221852249586444196740233431051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70389397573452762050552965747105109377181634017357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10055628224778966007221852249586444196740233431051 + (17527772222046432757213030417401367202102639732 : Int) * 7) * (70389397573452762050552965747105109377181634017357 : Int) = (10178322630333291036522343462508253767154951909175 : Int) * 7 * 10055628224778966007221852249586444196740233431051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082P07LogY ^ 2) * q11EdgeS004G003082P07LogH4)) = N3.frac (10178322630333291036522343462508253767154951909175) (70389397573452762050552965747105109377181634017357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70389397573452762050552965747105109377181634017357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70389397573452762050552965747105109377181634017357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10178322630333291036522343462508253767154951909175 : Int) * 70389397573452762050552965747105109377181634017357 = (10178322630333291036522343462508253767154951909175 : Int) * 70389397573452762050552965747105109377181634017357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082P07LogY ^ 2) * q11EdgeS004G003082P07LogH4)) = q11EdgeS004G003082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P07LogY ^ 2) 3 2 q11EdgeS004G003082P07LogH4 q11EdgeS004G003082P07LogH3 q11EdgeS004G003082P07LogH4_exact hBridge32
theorem q11EdgeS004G003082P07LogH2_exact : hsum (q11EdgeS004G003082P07LogY ^ 2) 2 4 = q11EdgeS004G003082P07LogH2 := by
  have hBridge1 : q11EdgeS004G003082P07LogY = N3.frac (-121702401537) (977809226239) := rfl
  have hInt2 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121702401537 : Int) * (-121702401537 : Int) * (956110882918111886085121 : Int) = (14811474539873179962369 : Int) * 977809226239 * 977809226239 := rfl
  have hBridge6 : (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) = N3.frac (14811474539873179962369) (956110882918111886085121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P07LogY ^ 2) = (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) := pow_two q11EdgeS004G003082P07LogY
  have hBridge8 : (q11EdgeS004G003082P07LogY ^ 2) = N3.frac (14811474539873179962369) (956110882918111886085121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P07LogH2 = N3.frac (68053848894516905459262787344496501389890728056702610048364322030522623072) (336500345310139613380242397385863691783983963912081269832032349372467225985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P07LogH3 = N3.frac (10178322630333291036522343462508253767154951909175) (70389397573452762050552965747105109377181634017357) := rfl
  have hInt19 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70389397573452762050552965747105109377181634017357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67300069062027922676048479477172738356796792782416253966406469874493445197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14811474539873179962369 : Int) * (10178322630333291036522343462508253767154951909175 : Int) * (67300069062027922676048479477172738356796792782416253966406469874493445197 : Int) = (150755966497796556642861573464752606618787054857271216391570431205835575 : Int) * 956110882918111886085121 * 70389397573452762050552965747105109377181634017357 := rfl
  have hBridge23 : ((q11EdgeS004G003082P07LogY ^ 2) * q11EdgeS004G003082P07LogH3) = N3.frac (150755966497796556642861573464752606618787054857271216391570431205835575) (67300069062027922676048479477172738356796792782416253966406469874493445197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67300069062027922676048479477172738356796792782416253966406469874493445197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (336500345310139613380242397385863691783983963912081269832032349372467225985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67300069062027922676048479477172738356796792782416253966406469874493445197 + (150755966497796556642861573464752606618787054857271216391570431205835575 : Int) * 5) * (336500345310139613380242397385863691783983963912081269832032349372467225985 : Int) = (68053848894516905459262787344496501389890728056702610048364322030522623072 : Int) * 5 * 67300069062027922676048479477172738356796792782416253966406469874493445197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082P07LogY ^ 2) * q11EdgeS004G003082P07LogH3)) = N3.frac (68053848894516905459262787344496501389890728056702610048364322030522623072) (336500345310139613380242397385863691783983963912081269832032349372467225985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (336500345310139613380242397385863691783983963912081269832032349372467225985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (336500345310139613380242397385863691783983963912081269832032349372467225985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68053848894516905459262787344496501389890728056702610048364322030522623072 : Int) * 336500345310139613380242397385863691783983963912081269832032349372467225985 = (68053848894516905459262787344496501389890728056702610048364322030522623072 : Int) * 336500345310139613380242397385863691783983963912081269832032349372467225985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082P07LogY ^ 2) * q11EdgeS004G003082P07LogH3)) = q11EdgeS004G003082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P07LogY ^ 2) 2 3 q11EdgeS004G003082P07LogH3 q11EdgeS004G003082P07LogH2 q11EdgeS004G003082P07LogH3_exact hBridge32
theorem q11EdgeS004G003082P07LogH1_exact : hsum (q11EdgeS004G003082P07LogY ^ 2) 1 5 = q11EdgeS004G003082P07LogH1 := by
  have hBridge1 : q11EdgeS004G003082P07LogY = N3.frac (-121702401537) (977809226239) := rfl
  have hInt2 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121702401537 : Int) * (-121702401537 : Int) * (956110882918111886085121 : Int) = (14811474539873179962369 : Int) * 977809226239 * 977809226239 := rfl
  have hBridge6 : (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) = N3.frac (14811474539873179962369) (956110882918111886085121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P07LogY ^ 2) = (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) := pow_two q11EdgeS004G003082P07LogY
  have hBridge8 : (q11EdgeS004G003082P07LogY ^ 2) = N3.frac (14811474539873179962369) (956110882918111886085121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P07LogH1 = N3.frac (324755575807451657090504503476049809605278140525815220161649115169638191574776003419684576846601889) (965194926770181347979328023586146615944992374361303555092617439701892537652052687109631021359207555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P07LogH2 = N3.frac (68053848894516905459262787344496501389890728056702610048364322030522623072) (336500345310139613380242397385863691783983963912081269832032349372467225985) := rfl
  have hInt19 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (336500345310139613380242397385863691783983963912081269832032349372467225985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (321731642256727115993109341195382205314997458120434518364205813233964179217350895703210340453069185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14811474539873179962369 : Int) * (68053848894516905459262787344496501389890728056702610048364322030522623072 : Int) * (321731642256727115993109341195382205314997458120434518364205813233964179217350895703210340453069185 : Int) = (1007977850241513699131720760222534763426894135126900599147767311891337452475035905491412131177568 : Int) * 956110882918111886085121 * 336500345310139613380242397385863691783983963912081269832032349372467225985 := rfl
  have hBridge23 : ((q11EdgeS004G003082P07LogY ^ 2) * q11EdgeS004G003082P07LogH2) = N3.frac (1007977850241513699131720760222534763426894135126900599147767311891337452475035905491412131177568) (321731642256727115993109341195382205314997458120434518364205813233964179217350895703210340453069185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (321731642256727115993109341195382205314997458120434518364205813233964179217350895703210340453069185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (965194926770181347979328023586146615944992374361303555092617439701892537652052687109631021359207555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 321731642256727115993109341195382205314997458120434518364205813233964179217350895703210340453069185 + (1007977850241513699131720760222534763426894135126900599147767311891337452475035905491412131177568 : Int) * 3) * (965194926770181347979328023586146615944992374361303555092617439701892537652052687109631021359207555 : Int) = (324755575807451657090504503476049809605278140525815220161649115169638191574776003419684576846601889 : Int) * 3 * 321731642256727115993109341195382205314997458120434518364205813233964179217350895703210340453069185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082P07LogY ^ 2) * q11EdgeS004G003082P07LogH2)) = N3.frac (324755575807451657090504503476049809605278140525815220161649115169638191574776003419684576846601889) (965194926770181347979328023586146615944992374361303555092617439701892537652052687109631021359207555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (965194926770181347979328023586146615944992374361303555092617439701892537652052687109631021359207555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (965194926770181347979328023586146615944992374361303555092617439701892537652052687109631021359207555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (324755575807451657090504503476049809605278140525815220161649115169638191574776003419684576846601889 : Int) * 965194926770181347979328023586146615944992374361303555092617439701892537652052687109631021359207555 = (324755575807451657090504503476049809605278140525815220161649115169638191574776003419684576846601889 : Int) * 965194926770181347979328023586146615944992374361303555092617439701892537652052687109631021359207555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082P07LogY ^ 2) * q11EdgeS004G003082P07LogH2)) = q11EdgeS004G003082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P07LogY ^ 2) 1 4 q11EdgeS004G003082P07LogH2 q11EdgeS004G003082P07LogH1 q11EdgeS004G003082P07LogH2_exact hBridge32
theorem q11EdgeS004G003082P07LogH0_exact : hsum (q11EdgeS004G003082P07LogY ^ 2) 0 6 = q11EdgeS004G003082P07LogH0 := by
  have hBridge1 : q11EdgeS004G003082P07LogY = N3.frac (-121702401537) (977809226239) := rfl
  have hInt2 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121702401537 : Int) * (-121702401537 : Int) * (956110882918111886085121 : Int) = (14811474539873179962369 : Int) * 977809226239 * 977809226239 := rfl
  have hBridge6 : (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) = N3.frac (14811474539873179962369) (956110882918111886085121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P07LogY ^ 2) = (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) := pow_two q11EdgeS004G003082P07LogY
  have hBridge8 : (q11EdgeS004G003082P07LogY ^ 2) = N3.frac (14811474539873179962369) (956110882918111886085121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P07LogH0 = N3.frac (309214494188358119740052572517274537795598891096055472830932418401985161454263144764408562907424804659166104550912793534732) (307611124540773478191075225905065063740386618755770378635222066748184904465985609460258748519128125598593581318538612096385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P07LogH1 = N3.frac (324755575807451657090504503476049809605278140525815220161649115169638191574776003419684576846601889) (965194926770181347979328023586146615944992374361303555092617439701892537652052687109631021359207555) := rfl
  have hInt19 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (965194926770181347979328023586146615944992374361303555092617439701892537652052687109631021359207555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (307611124540773478191075225905065063740386618755770378635222066748184904465985609460258748519128125598593581318538612096385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14811474539873179962369 : Int) * (324755575807451657090504503476049809605278140525815220161649115169638191574776003419684576846601889 : Int) * (307611124540773478191075225905065063740386618755770378635222066748184904465985609460258748519128125598593581318538612096385 : Int) = (1603369647584641548977346612209474055212272340285094195710351653800256988277535304149814388296679060572523232374181438347 : Int) * 956110882918111886085121 * 965194926770181347979328023586146615944992374361303555092617439701892537652052687109631021359207555 := rfl
  have hBridge23 : ((q11EdgeS004G003082P07LogY ^ 2) * q11EdgeS004G003082P07LogH1) = N3.frac (1603369647584641548977346612209474055212272340285094195710351653800256988277535304149814388296679060572523232374181438347) (307611124540773478191075225905065063740386618755770378635222066748184904465985609460258748519128125598593581318538612096385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (307611124540773478191075225905065063740386618755770378635222066748184904465985609460258748519128125598593581318538612096385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (307611124540773478191075225905065063740386618755770378635222066748184904465985609460258748519128125598593581318538612096385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 307611124540773478191075225905065063740386618755770378635222066748184904465985609460258748519128125598593581318538612096385 + (1603369647584641548977346612209474055212272340285094195710351653800256988277535304149814388296679060572523232374181438347 : Int) * 1) * (307611124540773478191075225905065063740386618755770378635222066748184904465985609460258748519128125598593581318538612096385 : Int) = (309214494188358119740052572517274537795598891096055472830932418401985161454263144764408562907424804659166104550912793534732 : Int) * 1 * 307611124540773478191075225905065063740386618755770378635222066748184904465985609460258748519128125598593581318538612096385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082P07LogY ^ 2) * q11EdgeS004G003082P07LogH1)) = N3.frac (309214494188358119740052572517274537795598891096055472830932418401985161454263144764408562907424804659166104550912793534732) (307611124540773478191075225905065063740386618755770378635222066748184904465985609460258748519128125598593581318538612096385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (307611124540773478191075225905065063740386618755770378635222066748184904465985609460258748519128125598593581318538612096385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (307611124540773478191075225905065063740386618755770378635222066748184904465985609460258748519128125598593581318538612096385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (309214494188358119740052572517274537795598891096055472830932418401985161454263144764408562907424804659166104550912793534732 : Int) * 307611124540773478191075225905065063740386618755770378635222066748184904465985609460258748519128125598593581318538612096385 = (309214494188358119740052572517274537795598891096055472830932418401985161454263144764408562907424804659166104550912793534732 : Int) * 307611124540773478191075225905065063740386618755770378635222066748184904465985609460258748519128125598593581318538612096385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082P07LogY ^ 2) * q11EdgeS004G003082P07LogH1)) = q11EdgeS004G003082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P07LogY ^ 2) 0 5 q11EdgeS004G003082P07LogH1 q11EdgeS004G003082P07LogH0 q11EdgeS004G003082P07LogH1_exact hBridge32
theorem q11EdgeS004G003082P07LogP0_exact : (q11EdgeS004G003082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G003082P07LogP0 := by
  have hBridge1 : q11EdgeS004G003082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G003082P07LogP1_exact : (q11EdgeS004G003082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G003082P07LogP1 := by
  have hBridge1 : q11EdgeS004G003082P07LogP1 = N3.frac (14811474539873179962369) (956110882918111886085121) := rfl
  have hBridge2 : q11EdgeS004G003082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082P07LogY = N3.frac (-121702401537) (977809226239) := rfl
  have hInt4 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121702401537 : Int) * (-121702401537 : Int) * (956110882918111886085121 : Int) = (14811474539873179962369 : Int) * 977809226239 * 977809226239 := rfl
  have hBridge8 : (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) = N3.frac (14811474539873179962369) (956110882918111886085121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P07LogY ^ 2) = (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) := pow_two q11EdgeS004G003082P07LogY
  have hBridge10 : (q11EdgeS004G003082P07LogY ^ 2) = N3.frac (14811474539873179962369) (956110882918111886085121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14811474539873179962369 : Int) * (956110882918111886085121 : Int) = (14811474539873179962369 : Int) * 1 * 956110882918111886085121 := rfl
  have hBridge15 : (q11EdgeS004G003082P07LogP0 * (q11EdgeS004G003082P07LogY ^ 2)) = N3.frac (14811474539873179962369) (956110882918111886085121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14811474539873179962369 : Int) * 956110882918111886085121 = (14811474539873179962369 : Int) * 956110882918111886085121 := rfl
  have hBridge19 : (q11EdgeS004G003082P07LogP0 * (q11EdgeS004G003082P07LogY ^ 2)) = q11EdgeS004G003082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P07LogY ^ 2) 0 q11EdgeS004G003082P07LogP0 q11EdgeS004G003082P07LogP1 q11EdgeS004G003082P07LogP0_exact hBridge19
theorem q11EdgeS004G003082P07LogP2_exact : (q11EdgeS004G003082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G003082P07LogP2 := by
  have hBridge1 : q11EdgeS004G003082P07LogP2 = N3.frac (219379778045311428082949286492464728256092161) (914148020434451455201986568144222199703657584641) := rfl
  have hBridge2 : q11EdgeS004G003082P07LogP1 = N3.frac (14811474539873179962369) (956110882918111886085121) := rfl
  have hBridge3 : q11EdgeS004G003082P07LogY = N3.frac (-121702401537) (977809226239) := rfl
  have hInt4 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121702401537 : Int) * (-121702401537 : Int) * (956110882918111886085121 : Int) = (14811474539873179962369 : Int) * 977809226239 * 977809226239 := rfl
  have hBridge8 : (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) = N3.frac (14811474539873179962369) (956110882918111886085121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P07LogY ^ 2) = (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) := pow_two q11EdgeS004G003082P07LogY
  have hBridge10 : (q11EdgeS004G003082P07LogY ^ 2) = N3.frac (14811474539873179962369) (956110882918111886085121) := hBridge9.trans hBridge8
  have hInt11 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (914148020434451455201986568144222199703657584641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14811474539873179962369 : Int) * (14811474539873179962369 : Int) * (914148020434451455201986568144222199703657584641 : Int) = (219379778045311428082949286492464728256092161 : Int) * 956110882918111886085121 * 956110882918111886085121 := rfl
  have hBridge15 : (q11EdgeS004G003082P07LogP1 * (q11EdgeS004G003082P07LogY ^ 2)) = N3.frac (219379778045311428082949286492464728256092161) (914148020434451455201986568144222199703657584641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (914148020434451455201986568144222199703657584641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (914148020434451455201986568144222199703657584641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (219379778045311428082949286492464728256092161 : Int) * 914148020434451455201986568144222199703657584641 = (219379778045311428082949286492464728256092161 : Int) * 914148020434451455201986568144222199703657584641 := rfl
  have hBridge19 : (q11EdgeS004G003082P07LogP1 * (q11EdgeS004G003082P07LogY ^ 2)) = q11EdgeS004G003082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P07LogY ^ 2) 1 q11EdgeS004G003082P07LogP1 q11EdgeS004G003082P07LogP2 q11EdgeS004G003082P07LogP1_exact hBridge19
theorem q11EdgeS004G003082P07LogP3_exact : (q11EdgeS004G003082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G003082P07LogP3 := by
  have hBridge1 : q11EdgeS004G003082P07LogP3 = N3.frac (3249337997081159431714457542061713245710688665709703143136975889409) (874026870935427567221408824378866731906451854317094207355928180188226561) := rfl
  have hBridge2 : q11EdgeS004G003082P07LogP2 = N3.frac (219379778045311428082949286492464728256092161) (914148020434451455201986568144222199703657584641) := rfl
  have hBridge3 : q11EdgeS004G003082P07LogY = N3.frac (-121702401537) (977809226239) := rfl
  have hInt4 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121702401537 : Int) * (-121702401537 : Int) * (956110882918111886085121 : Int) = (14811474539873179962369 : Int) * 977809226239 * 977809226239 := rfl
  have hBridge8 : (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) = N3.frac (14811474539873179962369) (956110882918111886085121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P07LogY ^ 2) = (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) := pow_two q11EdgeS004G003082P07LogY
  have hBridge10 : (q11EdgeS004G003082P07LogY ^ 2) = N3.frac (14811474539873179962369) (956110882918111886085121) := hBridge9.trans hBridge8
  have hInt11 : (914148020434451455201986568144222199703657584641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (874026870935427567221408824378866731906451854317094207355928180188226561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (219379778045311428082949286492464728256092161 : Int) * (14811474539873179962369 : Int) * (874026870935427567221408824378866731906451854317094207355928180188226561 : Int) = (3249337997081159431714457542061713245710688665709703143136975889409 : Int) * 914148020434451455201986568144222199703657584641 * 956110882918111886085121 := rfl
  have hBridge15 : (q11EdgeS004G003082P07LogP2 * (q11EdgeS004G003082P07LogY ^ 2)) = N3.frac (3249337997081159431714457542061713245710688665709703143136975889409) (874026870935427567221408824378866731906451854317094207355928180188226561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (874026870935427567221408824378866731906451854317094207355928180188226561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (874026870935427567221408824378866731906451854317094207355928180188226561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3249337997081159431714457542061713245710688665709703143136975889409 : Int) * 874026870935427567221408824378866731906451854317094207355928180188226561 = (3249337997081159431714457542061713245710688665709703143136975889409 : Int) * 874026870935427567221408824378866731906451854317094207355928180188226561 := rfl
  have hBridge19 : (q11EdgeS004G003082P07LogP2 * (q11EdgeS004G003082P07LogY ^ 2)) = q11EdgeS004G003082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P07LogY ^ 2) 2 q11EdgeS004G003082P07LogP2 q11EdgeS004G003082P07LogP3 q11EdgeS004G003082P07LogP2_exact hBridge19
theorem q11EdgeS004G003082P07LogP4_exact : (q11EdgeS004G003082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G003082P07LogP4 := by
  have hBridge1 : q11EdgeS004G003082P07LogP4 = N3.frac (48127487015210106069453885626866906767293611138880478449607064386640788885177610925649921) (835666603264226275306777509598395338480512878234894852894041073334971894071041287540806079098881) := rfl
  have hBridge2 : q11EdgeS004G003082P07LogP3 = N3.frac (3249337997081159431714457542061713245710688665709703143136975889409) (874026870935427567221408824378866731906451854317094207355928180188226561) := rfl
  have hBridge3 : q11EdgeS004G003082P07LogY = N3.frac (-121702401537) (977809226239) := rfl
  have hInt4 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121702401537 : Int) * (-121702401537 : Int) * (956110882918111886085121 : Int) = (14811474539873179962369 : Int) * 977809226239 * 977809226239 := rfl
  have hBridge8 : (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) = N3.frac (14811474539873179962369) (956110882918111886085121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P07LogY ^ 2) = (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) := pow_two q11EdgeS004G003082P07LogY
  have hBridge10 : (q11EdgeS004G003082P07LogY ^ 2) = N3.frac (14811474539873179962369) (956110882918111886085121) := hBridge9.trans hBridge8
  have hInt11 : (874026870935427567221408824378866731906451854317094207355928180188226561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (835666603264226275306777509598395338480512878234894852894041073334971894071041287540806079098881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3249337997081159431714457542061713245710688665709703143136975889409 : Int) * (14811474539873179962369 : Int) * (835666603264226275306777509598395338480512878234894852894041073334971894071041287540806079098881 : Int) = (48127487015210106069453885626866906767293611138880478449607064386640788885177610925649921 : Int) * 874026870935427567221408824378866731906451854317094207355928180188226561 * 956110882918111886085121 := rfl
  have hBridge15 : (q11EdgeS004G003082P07LogP3 * (q11EdgeS004G003082P07LogY ^ 2)) = N3.frac (48127487015210106069453885626866906767293611138880478449607064386640788885177610925649921) (835666603264226275306777509598395338480512878234894852894041073334971894071041287540806079098881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (835666603264226275306777509598395338480512878234894852894041073334971894071041287540806079098881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (835666603264226275306777509598395338480512878234894852894041073334971894071041287540806079098881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48127487015210106069453885626866906767293611138880478449607064386640788885177610925649921 : Int) * 835666603264226275306777509598395338480512878234894852894041073334971894071041287540806079098881 = (48127487015210106069453885626866906767293611138880478449607064386640788885177610925649921 : Int) * 835666603264226275306777509598395338480512878234894852894041073334971894071041287540806079098881 := rfl
  have hBridge19 : (q11EdgeS004G003082P07LogP3 * (q11EdgeS004G003082P07LogY ^ 2)) = q11EdgeS004G003082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P07LogY ^ 2) 3 q11EdgeS004G003082P07LogP3 q11EdgeS004G003082P07LogP4 q11EdgeS004G003082P07LogP3_exact hBridge19
theorem q11EdgeS004G003082P07LogP5_exact : (q11EdgeS004G003082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G003082P07LogP5 := by
  have hBridge1 : q11EdgeS004G003082P07LogP5 = N3.frac (712839048593861549084061289145311486277504594947331866334715004122680308255645942823191886688801740275647822849) (798989933872138904392403184169000165559445763002000983468109264280999751859702881714957788361371754801541769658541849601) := rfl
  have hBridge2 : q11EdgeS004G003082P07LogP4 = N3.frac (48127487015210106069453885626866906767293611138880478449607064386640788885177610925649921) (835666603264226275306777509598395338480512878234894852894041073334971894071041287540806079098881) := rfl
  have hBridge3 : q11EdgeS004G003082P07LogY = N3.frac (-121702401537) (977809226239) := rfl
  have hInt4 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121702401537 : Int) * (-121702401537 : Int) * (956110882918111886085121 : Int) = (14811474539873179962369 : Int) * 977809226239 * 977809226239 := rfl
  have hBridge8 : (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) = N3.frac (14811474539873179962369) (956110882918111886085121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P07LogY ^ 2) = (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) := pow_two q11EdgeS004G003082P07LogY
  have hBridge10 : (q11EdgeS004G003082P07LogY ^ 2) = N3.frac (14811474539873179962369) (956110882918111886085121) := hBridge9.trans hBridge8
  have hInt11 : (835666603264226275306777509598395338480512878234894852894041073334971894071041287540806079098881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (798989933872138904392403184169000165559445763002000983468109264280999751859702881714957788361371754801541769658541849601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48127487015210106069453885626866906767293611138880478449607064386640788885177610925649921 : Int) * (14811474539873179962369 : Int) * (798989933872138904392403184169000165559445763002000983468109264280999751859702881714957788361371754801541769658541849601 : Int) = (712839048593861549084061289145311486277504594947331866334715004122680308255645942823191886688801740275647822849 : Int) * 835666603264226275306777509598395338480512878234894852894041073334971894071041287540806079098881 * 956110882918111886085121 := rfl
  have hBridge15 : (q11EdgeS004G003082P07LogP4 * (q11EdgeS004G003082P07LogY ^ 2)) = N3.frac (712839048593861549084061289145311486277504594947331866334715004122680308255645942823191886688801740275647822849) (798989933872138904392403184169000165559445763002000983468109264280999751859702881714957788361371754801541769658541849601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (798989933872138904392403184169000165559445763002000983468109264280999751859702881714957788361371754801541769658541849601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (798989933872138904392403184169000165559445763002000983468109264280999751859702881714957788361371754801541769658541849601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (712839048593861549084061289145311486277504594947331866334715004122680308255645942823191886688801740275647822849 : Int) * 798989933872138904392403184169000165559445763002000983468109264280999751859702881714957788361371754801541769658541849601 = (712839048593861549084061289145311486277504594947331866334715004122680308255645942823191886688801740275647822849 : Int) * 798989933872138904392403184169000165559445763002000983468109264280999751859702881714957788361371754801541769658541849601 := rfl
  have hBridge19 : (q11EdgeS004G003082P07LogP4 * (q11EdgeS004G003082P07LogY ^ 2)) = q11EdgeS004G003082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P07LogY ^ 2) 4 q11EdgeS004G003082P07LogP4 q11EdgeS004G003082P07LogP5 q11EdgeS004G003082P07LogP4_exact hBridge19
theorem q11EdgeS004G003082P07LogP6_exact : (q11EdgeS004G003082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G003082P07LogP6 := by
  have hBridge1 : q11EdgeS004G003082P07LogP6 = N3.frac (10558197419275400859576014344684914833097099908278488906307318361967460403423353056546438652788702209751042585446337819253386598369281) (763922971117174558255509837042244492521779548070750585745623095042331711789251707324736763631965061690496629599150681645366928604207198265886721) := rfl
  have hBridge2 : q11EdgeS004G003082P07LogP5 = N3.frac (712839048593861549084061289145311486277504594947331866334715004122680308255645942823191886688801740275647822849) (798989933872138904392403184169000165559445763002000983468109264280999751859702881714957788361371754801541769658541849601) := rfl
  have hBridge3 : q11EdgeS004G003082P07LogY = N3.frac (-121702401537) (977809226239) := rfl
  have hInt4 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121702401537 : Int) * (-121702401537 : Int) * (956110882918111886085121 : Int) = (14811474539873179962369 : Int) * 977809226239 * 977809226239 := rfl
  have hBridge8 : (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) = N3.frac (14811474539873179962369) (956110882918111886085121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P07LogY ^ 2) = (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) := pow_two q11EdgeS004G003082P07LogY
  have hBridge10 : (q11EdgeS004G003082P07LogY ^ 2) = N3.frac (14811474539873179962369) (956110882918111886085121) := hBridge9.trans hBridge8
  have hInt11 : (798989933872138904392403184169000165559445763002000983468109264280999751859702881714957788361371754801541769658541849601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (763922971117174558255509837042244492521779548070750585745623095042331711789251707324736763631965061690496629599150681645366928604207198265886721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (712839048593861549084061289145311486277504594947331866334715004122680308255645942823191886688801740275647822849 : Int) * (14811474539873179962369 : Int) * (763922971117174558255509837042244492521779548070750585745623095042331711789251707324736763631965061690496629599150681645366928604207198265886721 : Int) = (10558197419275400859576014344684914833097099908278488906307318361967460403423353056546438652788702209751042585446337819253386598369281 : Int) * 798989933872138904392403184169000165559445763002000983468109264280999751859702881714957788361371754801541769658541849601 * 956110882918111886085121 := rfl
  have hBridge15 : (q11EdgeS004G003082P07LogP5 * (q11EdgeS004G003082P07LogY ^ 2)) = N3.frac (10558197419275400859576014344684914833097099908278488906307318361967460403423353056546438652788702209751042585446337819253386598369281) (763922971117174558255509837042244492521779548070750585745623095042331711789251707324736763631965061690496629599150681645366928604207198265886721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (763922971117174558255509837042244492521779548070750585745623095042331711789251707324736763631965061690496629599150681645366928604207198265886721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (763922971117174558255509837042244492521779548070750585745623095042331711789251707324736763631965061690496629599150681645366928604207198265886721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10558197419275400859576014344684914833097099908278488906307318361967460403423353056546438652788702209751042585446337819253386598369281 : Int) * 763922971117174558255509837042244492521779548070750585745623095042331711789251707324736763631965061690496629599150681645366928604207198265886721 = (10558197419275400859576014344684914833097099908278488906307318361967460403423353056546438652788702209751042585446337819253386598369281 : Int) * 763922971117174558255509837042244492521779548070750585745623095042331711789251707324736763631965061690496629599150681645366928604207198265886721 := rfl
  have hBridge19 : (q11EdgeS004G003082P07LogP5 * (q11EdgeS004G003082P07LogY ^ 2)) = q11EdgeS004G003082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P07LogY ^ 2) 5 q11EdgeS004G003082P07LogP5 q11EdgeS004G003082P07LogP6 q11EdgeS004G003082P07LogP5_exact hBridge19
def q11EdgeS004G003082P07LogPositive : QI := ⟨((486996744247 : Rat) / 1099511627776), ((486996744257 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G003082P07LogPositive_exact : logPos q11EdgeS004G003082P07LogArgument q11EdgeS004G003082P07LogK = q11EdgeS004G003082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G003082P07LogArgument q11EdgeS004G003082P07LogK q11EdgeS004G003082P07LogDown q11EdgeS004G003082P07LogUp q11EdgeS004G003082P07LogY q11EdgeS004G003082P07LogH0 q11EdgeS004G003082P07LogP6 q11EdgeS004G003082P07LogPositive
    q11EdgeS004G003082P07LogDown_exact q11EdgeS004G003082P07LogUp_exact q11EdgeS004G003082P07LogY_exact q11EdgeS004G003082P07LogH0_exact q11EdgeS004G003082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P07LogDown = N3.frac (428053412351) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G003082P07LogUp = N3.frac (856106824703) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G003082P07LogY = N3.frac (-121702401537) (977809226239) := rfl
  have hBridge7 : q11EdgeS004G003082P07LogH0 = N3.frac (309214494188358119740052572517274537795598891096055472830932418401985161454263144764408562907424804659166104550912793534732) (307611124540773478191075225905065063740386618755770378635222066748184904465985609460258748519128125598593581318538612096385) := rfl
  have hBridge8 : q11EdgeS004G003082P07LogP6 = N3.frac (10558197419275400859576014344684914833097099908278488906307318361967460403423353056546438652788702209751042585446337819253386598369281) (763922971117174558255509837042244492521779548070750585745623095042331711789251707324736763631965061690496629599150681645366928604207198265886721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (428053412351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428053412350 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G003082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (977809226239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 977809226238 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-121702401537 : Int) * 1 < (0 : Int) * 977809226239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121702401536 rfl
  have hBridge16 : q11EdgeS004G003082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G003082P07LogY) = N3.frac (121702401537) (977809226239) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-121702401537) (977809226239))
  have hInt18 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (307611124540773478191075225905065063740386618755770378635222066748184904465985609460258748519128125598593581318538612096385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (300784995669722378916588008037673798446938654860289318849662545918981092293585524280844445310219159582463198455712165680211182539046015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-121702401537 : Int) * (309214494188358119740052572517274537795598891096055472830932418401985161454263144764408562907424804659166104550912793534732 : Int) * (300784995669722378916588008037673798446938654860289318849662545918981092293585524280844445310219159582463198455712165680211182539046015 : Int) = (-37632146532771912799358204241987156667666059075564077191296531298468885997222508104578410189280537735263621683635311858634331419683084 : Int) * 977809226239 * 307611124540773478191075225905065063740386618755770378635222066748184904465985609460258748519128125598593581318538612096385 := rfl
  have hBridge22 : (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogH0) = N3.frac (-37632146532771912799358204241987156667666059075564077191296531298468885997222508104578410189280537735263621683635311858634331419683084) (300784995669722378916588008037673798446938654860289318849662545918981092293585524280844445310219159582463198455712165680211182539046015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (300784995669722378916588008037673798446938654860289318849662545918981092293585524280844445310219159582463198455712165680211182539046015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (300784995669722378916588008037673798446938654860289318849662545918981092293585524280844445310219159582463198455712165680211182539046015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-37632146532771912799358204241987156667666059075564077191296531298468885997222508104578410189280537735263621683635311858634331419683084 : Int) * (300784995669722378916588008037673798446938654860289318849662545918981092293585524280844445310219159582463198455712165680211182539046015 : Int) = (-75264293065543825598716408483974313335332118151128154382593062596937771994445016209156820378561075470527243367270623717268662839366168 : Int) * 1 * 300784995669722378916588008037673798446938654860289318849662545918981092293585524280844445310219159582463198455712165680211182539046015 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogH0)) = N3.frac (-75264293065543825598716408483974313335332118151128154382593062596937771994445016209156820378561075470527243367270623717268662839366168) (300784995669722378916588008037673798446938654860289318849662545918981092293585524280844445310219159582463198455712165680211182539046015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (763922971117174558255509837042244492521779548070750585745623095042331711789251707324736763631965061690496629599150681645366928604207198265886721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (746970929294282400211716703416730067588580481754395735475883741444270728055020566176010543551328792338666410687982912751225655857719796816400757250234872319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (121702401537 : Int) * (10558197419275400859576014344684914833097099908278488906307318361967460403423353056546438652788702209751042585446337819253386598369281 : Int) * (746970929294282400211716703416730067588580481754395735475883741444270728055020566176010543551328792338666410687982912751225655857719796816400757250234872319 : Int) = (1284957981827571978998755049350915426764230590347514527295013231209856975345576923090730943409027961148240581538376837644924585341832785667984897 : Int) * 977809226239 * 763922971117174558255509837042244492521779548070750585745623095042331711789251707324736763631965061690496629599150681645366928604207198265886721 := rfl
  have hBridge32 : ((-q11EdgeS004G003082P07LogY) * q11EdgeS004G003082P07LogP6) = N3.frac (1284957981827571978998755049350915426764230590347514527295013231209856975345576923090730943409027961148240581538376837644924585341832785667984897) (746970929294282400211716703416730067588580481754395735475883741444270728055020566176010543551328792338666410687982912751225655857719796816400757250234872319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (977809226239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-121702401537 : Int) * (-121702401537 : Int) * (956110882918111886085121 : Int) = (14811474539873179962369 : Int) * 977809226239 * 977809226239 := rfl
  have hBridge37 : (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) = N3.frac (14811474539873179962369) (956110882918111886085121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G003082P07LogY ^ 2) = (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogY) := pow_two q11EdgeS004G003082P07LogY
  have hBridge39 : (q11EdgeS004G003082P07LogY ^ 2) = N3.frac (14811474539873179962369) (956110882918111886085121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 956110882918111886085121 - (14811474539873179962369 : Int) * 1) * (956110882918111886085121 : Int) = (941299408378238706122752 : Int) * 1 * 956110882918111886085121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G003082P07LogY ^ 2)) = N3.frac (941299408378238706122752) (956110882918111886085121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (746970929294282400211716703416730067588580481754395735475883741444270728055020566176010543551328792338666410687982912751225655857719796816400757250234872319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (956110882918111886085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (735399320708989003589063192506138388902002657583433971752222472680617461069195278512123714171787182138123160352589035134433750210805761184766135758674198528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (941299408378238706122752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1284957981827571978998755049350915426764230590347514527295013231209856975345576923090730943409027961148240581538376837644924585341832785667984897 : Int) * 956110882918111886085121 * (735399320708989003589063192506138388902002657583433971752222472680617461069195278512123714171787182138123160352589035134433750210805761184766135758674198528 : Int) = (1284957981827571978998755049350915426764230590347514527295013231209856975345576923090730943409027961148240581538376837644924585341832785667984897 : Int) * 746970929294282400211716703416730067588580481754395735475883741444270728055020566176010543551328792338666410687982912751225655857719796816400757250234872319 * (941299408378238706122752 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G003082P07LogY) * q11EdgeS004G003082P07LogP6) / ((1 : Rat) - (q11EdgeS004G003082P07LogY ^ 2))) = N3.frac (1284957981827571978998755049350915426764230590347514527295013231209856975345576923090730943409027961148240581538376837644924585341832785667984897) (735399320708989003589063192506138388902002657583433971752222472680617461069195278512123714171787182138123160352589035134433750210805761184766135758674198528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (735399320708989003589063192506138388902002657583433971752222472680617461069195278512123714171787182138123160352589035134433750210805761184766135758674198528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (367699660354494501794531596253069194451001328791716985876111236340308730534597639256061857085893591069061580176294517567216875105402880592383067879337099264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1284957981827571978998755049350915426764230590347514527295013231209856975345576923090730943409027961148240581538376837644924585341832785667984897 : Int) * (367699660354494501794531596253069194451001328791716985876111236340308730534597639256061857085893591069061580176294517567216875105402880592383067879337099264 : Int) = (1284957981827571978998755049350915426764230590347514527295013231209856975345576923090730943409027961148240581538376837644924585341832785667984897 : Int) * 1 * 735399320708989003589063192506138388902002657583433971752222472680617461069195278512123714171787182138123160352589035134433750210805761184766135758674198528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G003082P07LogY) * q11EdgeS004G003082P07LogP6) / ((1 : Rat) - (q11EdgeS004G003082P07LogY ^ 2)))) = N3.frac (1284957981827571978998755049350915426764230590347514527295013231209856975345576923090730943409027961148240581538376837644924585341832785667984897) (367699660354494501794531596253069194451001328791716985876111236340308730534597639256061857085893591069061580176294517567216875105402880592383067879337099264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G003082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G003082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G003082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G003082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((856106824703 : Int) * 549755813888 - (428053412351 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G003082P07LogUp - q11EdgeS004G003082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (856106824702 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (428053412351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (856106824702 : Int) = (1 : Int) * 1099511627776 * (428053412351 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G003082P07LogUp - q11EdgeS004G003082P07LogDown) / q11EdgeS004G003082P07LogDown) = N3.frac (1) (856106824702) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (300784995669722378916588008037673798446938654860289318849662545918981092293585524280844445310219159582463198455712165680211182539046015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (367699660354494501794531596253069194451001328791716985876111236340308730534597639256061857085893591069061580176294517567216875105402880592383067879337099264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (141564369236480383190894664557431639863635511584811039562302825991018861255820091113583814978069032561588708367873389263378496915580109028067481133544783216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-75264293065543825598716408483974313335332118151128154382593062596937771994445016209156820378561075470527243367270623717268662839366168 : Int) * 367699660354494501794531596253069194451001328791716985876111236340308730534597639256061857085893591069061580176294517567216875105402880592383067879337099264 - (1284957981827571978998755049350915426764230590347514527295013231209856975345576923090730943409027961148240581538376837644924585341832785667984897 : Int) * 300784995669722378916588008037673798446938654860289318849662545918981092293585524280844445310219159582463198455712165680211182539046015) * (141564369236480383190894664557431639863635511584811039562302825991018861255820091113583814978069032561588708367873389263378496915580109028067481133544783216640 : Int) = (-35423117267796097353244571786405022651797167882535411583647777617274569853628234489423520469622177389721678251308802366890992758542688726798031695160416112513 : Int) * 300784995669722378916588008037673798446938654860289318849662545918981092293585524280844445310219159582463198455712165680211182539046015 * 367699660354494501794531596253069194451001328791716985876111236340308730534597639256061857085893591069061580176294517567216875105402880592383067879337099264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P07LogY) * q11EdgeS004G003082P07LogP6) / ((1 : Rat) - (q11EdgeS004G003082P07LogY ^ 2))))) = N3.frac (-35423117267796097353244571786405022651797167882535411583647777617274569853628234489423520469622177389721678251308802366890992758542688726798031695160416112513) (141564369236480383190894664557431639863635511584811039562302825991018861255820091113583814978069032561588708367873389263378496915580109028067481133544783216640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G003082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (141564369236480383190894664557431639863635511584811039562302825991018861255820091113583814978069032561588708367873389263378496915580109028067481133544783216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (13500630305908239668931452232115901934016753347855667072515757178403745771009453879698163507277396446379538380420054365480279628332148459250209916452864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-35423117267796097353244571786405022651797167882535411583647777617274569853628234489423520469622177389721678251308802366890992758542688726798031695160416112513 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 141564369236480383190894664557431639863635511584811039562302825991018861255820091113583814978069032561588708367873389263378496915580109028067481133544783216640) * (13500630305908239668931452232115901934016753347855667072515757178403745771009453879698163507277396446379538380420054365480279628332148459250209916452864000000000000000000000 : Int) = (5979712117788060943163577159738626984131131598530081705350586520158953027844360941150029629397292685063348272381751767559464613389331824519955442431563819760407315394179663 : Int) * 141564369236480383190894664557431639863635511584811039562302825991018861255820091113583814978069032561588708367873389263378496915580109028067481133544783216640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P07LogY) * q11EdgeS004G003082P07LogP6) / ((1 : Rat) - (q11EdgeS004G003082P07LogY ^ 2))))) + ((q11EdgeS004G003082P07LogK : Rat) * L2.lo)) = N3.frac (5979712117788060943163577159738626984131131598530081705350586520158953027844360941150029629397292685063348272381751767559464613389331824519955442431563819760407315394179663) (13500630305908239668931452232115901934016753347855667072515757178403745771009453879698163507277396446379538380420054365480279628332148459250209916452864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (300784995669722378916588008037673798446938654860289318849662545918981092293585524280844445310219159582463198455712165680211182539046015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (367699660354494501794531596253069194451001328791716985876111236340308730534597639256061857085893591069061580176294517567216875105402880592383067879337099264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (141564369236480383190894664557431639863635511584811039562302825991018861255820091113583814978069032561588708367873389263378496915580109028067481133544783216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-75264293065543825598716408483974313335332118151128154382593062596937771994445016209156820378561075470527243367270623717268662839366168 : Int) * 367699660354494501794531596253069194451001328791716985876111236340308730534597639256061857085893591069061580176294517567216875105402880592383067879337099264 + (1284957981827571978998755049350915426764230590347514527295013231209856975345576923090730943409027961148240581538376837644924585341832785667984897 : Int) * 300784995669722378916588008037673798446938654860289318849662545918981092293585524280844445310219159582463198455712165680211182539046015) * (141564369236480383190894664557431639863635511584811039562302825991018861255820091113583814978069032561588708367873389263378496915580109028067481133544783216640 : Int) = (-35423117266806679707237341362575981263796963003926954029080191431257409665596644618407426238842314563296726721224657119106442593556096796084820450196067741823 : Int) * 300784995669722378916588008037673798446938654860289318849662545918981092293585524280844445310219159582463198455712165680211182539046015 * 367699660354494501794531596253069194451001328791716985876111236340308730534597639256061857085893591069061580176294517567216875105402880592383067879337099264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P07LogY) * q11EdgeS004G003082P07LogP6) / ((1 : Rat) - (q11EdgeS004G003082P07LogY ^ 2))))) = N3.frac (-35423117266806679707237341362575981263796963003926954029080191431257409665596644618407426238842314563296726721224657119106442593556096796084820450196067741823) (141564369236480383190894664557431639863635511584811039562302825991018861255820091113583814978069032561588708367873389263378496915580109028067481133544783216640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (141564369236480383190894664557431639863635511584811039562302825991018861255820091113583814978069032561588708367873389263378496915580109028067481133544783216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (856106824702 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (141564369236480383190894664557431639863635511584811039562302825991018861255820091113583814978069032561588708367873389263378496915580109028067481133544783216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-35423117266806679707237341362575981263796963003926954029080191431257409665596644618407426238842314563296726721224657119106442593556096796084820450196067741823 : Int) * 856106824702 + (1 : Int) * 141564369236480383190894664557431639863635511584811039562302825991018861255820091113583814978069032561588708367873389263378496915580109028067481133544783216640) * (141564369236480383190894664557431639863635511584811039562302825991018861255820091113583814978069032561588708367873389263378496915580109028067481133544783216640 : Int) = (-35423117266641321407137634580515684891774230959095504798495465149842060292750804995105882884299563739377283282504748709187614887189909196292348273880659685503 : Int) * 141564369236480383190894664557431639863635511584811039562302825991018861255820091113583814978069032561588708367873389263378496915580109028067481133544783216640 * 856106824702 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P07LogY) * q11EdgeS004G003082P07LogP6) / ((1 : Rat) - (q11EdgeS004G003082P07LogY ^ 2))))) + ((q11EdgeS004G003082P07LogUp - q11EdgeS004G003082P07LogDown) / q11EdgeS004G003082P07LogDown)) = N3.frac (-35423117266641321407137634580515684891774230959095504798495465149842060292750804995105882884299563739377283282504748709187614887189909196292348273880659685503) (141564369236480383190894664557431639863635511584811039562302825991018861255820091113583814978069032561588708367873389263378496915580109028067481133544783216640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G003082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (141564369236480383190894664557431639863635511584811039562302825991018861255820091113583814978069032561588708367873389263378496915580109028067481133544783216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (13500630305908239668931452232115901934016753347855667072515757178403745771009453879698163507277396446379538380420054365480279628332148459250209916452864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-35423117266641321407137634580515684891774230959095504798495465149842060292750804995105882884299563739377283282504748709187614887189909196292348273880659685503 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 141564369236480383190894664557431639863635511584811039562302825991018861255820091113583814978069032561588708367873389263378496915580109028067481133544783216640) * (13500630305908239668931452232115901934016753347855667072515757178403745771009453879698163507277396446379538380420054365480279628332148459250209916452864000000000000000000000 : Int) = (5979712117898188959277669183123276083787602048740399166842738541473318472069646692522238839466799687079223019065074930617265533849141406254523267576840512726684197673913777 : Int) * 141564369236480383190894664557431639863635511584811039562302825991018861255820091113583814978069032561588708367873389263378496915580109028067481133544783216640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P07LogY) * q11EdgeS004G003082P07LogP6) / ((1 : Rat) - (q11EdgeS004G003082P07LogY ^ 2))))) + ((q11EdgeS004G003082P07LogUp - q11EdgeS004G003082P07LogDown) / q11EdgeS004G003082P07LogDown)) + ((q11EdgeS004G003082P07LogK : Rat) * L2.hi)) = N3.frac (5979712117898188959277669183123276083787602048740399166842738541473318472069646692522238839466799687079223019065074930617265533849141406254523267576840512726684197673913777) (13500630305908239668931452232115901934016753347855667072515757178403745771009453879698163507277396446379538380420054365480279628332148459250209916452864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13500630305908239668931452232115901934016753347855667072515757178403745771009453879698163507277396446379538380420054365480279628332148459250209916452864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (486996744247 : Int) * 13500630305908239668931452232115901934016753347855667072515757178403745771009453879698163507277396446379538380420054365480279628332148459250209916452864000000000000000000000 ≤ (5979712117788060943163577159738626984131131598530081705350586520158953027844360941150029629397292685063348272381751767559464613389331824519955442431563819760407315394179663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1330765095884147481147352203208725377731741568765992047650550953978312715835980140088541479977078899911502172036524461859240433426618239060348107320313665832704341325119488 rfl
  have hInt115 : (5979712117788060943163577159738626984131131598530081705350586520158953027844360941150029629397292685063348272381751767559464613389331824519955442431563819760407315394179663 : Int) * 1099511627776 < ((486996744247 : Int)+1) * 13500630305908239668931452232115901934016753347855667072515757178403745771009453879698163507277396446379538380420054365480279628332148459250209916452864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12169865210024092187784100028907176556285011779089675024865206224425433055173473739609622027300317546468036208383529903621039194905530220189861809132550334167295658674880511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P07LogY) * q11EdgeS004G003082P07LogP6) / ((1 : Rat) - (q11EdgeS004G003082P07LogY ^ 2))))) + ((q11EdgeS004G003082P07LogK : Rat) * L2.lo))) = N3.frac (486996744247) 1099511627776 := root129_rdn_cert (486996744247 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13500630305908239668931452232115901934016753347855667072515757178403745771009453879698163507277396446379538380420054365480279628332148459250209916452864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((486996744257 : Int)-1) * 13500630305908239668931452232115901934016753347855667072515757178403745771009453879698163507277396446379538380420054365480279628332148459250209916452864000000000000000000000 < (5979712117898188959277669183123276083787602048740399166842738541473318472069646692522238839466799687079223019065074930617265533849141406254523267576840512726684197673913777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 912126604056869224677270648024275093170675073017255199615332941013876526747869435547843802784667000807964954983794802253059378413669099167779220509802375541489801942269951 rfl
  have hInt119 : (5979712117898188959277669183123276083787602048740399166842738541473318472069646692522238839466799687079223019065074930617265533849141406254523267576840512726684197673913777 : Int) * 1099511627776 ≤ (486996744257 : Int) * 13500630305908239668931452232115901934016753347855667072515757178403745771009453879698163507277396446379538380420054365480279628332148459250209916452864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12588503701851370444254181584091626840846078274838411872900424237389869244261584444150319704492729445571573425436259563227220249918479360082430695943061624458510198057730048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P07LogY) * q11EdgeS004G003082P07LogP6) / ((1 : Rat) - (q11EdgeS004G003082P07LogY ^ 2))))) + ((q11EdgeS004G003082P07LogUp - q11EdgeS004G003082P07LogDown) / q11EdgeS004G003082P07LogDown)) + ((q11EdgeS004G003082P07LogK : Rat) * L2.hi))) = N3.frac (486996744257) 1099511627776 := root129_rup_cert (486996744257 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G003082P07LogPositive.lo = N3.frac (486996744247) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G003082P07LogPositive.hi = N3.frac (486996744257) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (486996744247 : Int) * 1099511627776 = (486996744247 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P07LogY) * q11EdgeS004G003082P07LogP6) / ((1 : Rat) - (q11EdgeS004G003082P07LogY ^ 2))))) + ((q11EdgeS004G003082P07LogK : Rat) * L2.lo))) = q11EdgeS004G003082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (486996744257 : Int) * 1099511627776 = (486996744257 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G003082P07LogY * q11EdgeS004G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P07LogY) * q11EdgeS004G003082P07LogP6) / ((1 : Rat) - (q11EdgeS004G003082P07LogY ^ 2))))) + ((q11EdgeS004G003082P07LogUp - q11EdgeS004G003082P07LogDown) / q11EdgeS004G003082P07LogDown)) + ((q11EdgeS004G003082P07LogK : Rat) * L2.hi))) = q11EdgeS004G003082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G003082P07LogValue : QI := ⟨((486996744247 : Rat) / 1099511627776), ((486996744257 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G003082P07LogValue_exact : logI q11EdgeS004G003082P07LogArgument = q11EdgeS004G003082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G003082P07LogArgument q11EdgeS004G003082P07LogK q11EdgeS004G003082P07LogPositive q11EdgeS004G003082P07LogValue q11EdgeS004G003082P07LogK_exact q11EdgeS004G003082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P07LogArgument = N3.frac (1124261910071219657032880873952884726329) (721953737034156069570475754555344140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (721953737034156069570475754555344140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 721953737034156069570475754555344140624 rfl
  have hInt7 : (0 : Int) * 721953737034156069570475754555344140625 < (1124261910071219657032880873952884726329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1124261910071219657032880873952884726328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G003082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082P07LogPositive.lo = N3.frac (486996744247) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G003082P07LogPositive.hi = N3.frac (486996744257) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G003082P07LogValue.lo = N3.frac (486996744247) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G003082P07LogValue.hi = N3.frac (486996744257) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (486996744247 : Int) * 1099511627776 = (486996744247 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G003082P07LogPositive.lo = q11EdgeS004G003082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (486996744257 : Int) * 1099511627776 = (486996744257 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G003082P07LogPositive.hi = q11EdgeS004G003082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G003082P07AtanMagnitude : Rat := ((29651400232167857323 : Rat) / 15654276551250000000)
def q11EdgeS004G003082P07AtanReduced : Rat := ((15654276551250000000 : Rat) / 29651400232167857323)
def q11EdgeS004G003082P07AtanRatio : Rat := ((1657152870332142677 : Rat) / 74957077015585714646)
def q11EdgeS004G003082P07AtanDown : Rat := ((24308029641 : Rat) / 1099511627776)
def q11EdgeS004G003082P07AtanUp : Rat := ((12154014821 : Rat) / 549755813888)
def q11EdgeS004G003082P07AtanIndex : Nat := 2
theorem q11EdgeS004G003082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G003082P07AtanArgument = q11EdgeS004G003082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G003082P07AtanArgument = N3.frac (29651400232167857323) (15654276551250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15654276551250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654276551249999999 rfl
  have hInt5 : (0 : Int) * 15654276551250000000 ≤ (29651400232167857323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29651400232167857323 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G003082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G003082P07AtanMagnitude = N3.frac (29651400232167857323) (15654276551250000000) := rfl
  have hInt8 : (15654276551250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15654276551250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29651400232167857323 : Int) * 15654276551250000000 = (29651400232167857323 : Int) * 15654276551250000000 := rfl
  have hBridge11 : q11EdgeS004G003082P07AtanArgument = q11EdgeS004G003082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G003082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G003082P07AtanMagnitude = q11EdgeS004G003082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G003082P07AtanMagnitude = N3.frac (29651400232167857323) (15654276551250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15654276551250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654276551249999999 rfl
  have hInt5 : (1 : Int) * 15654276551250000000 < (29651400232167857323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13997123680917857322 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G003082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15654276551250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29651400232167857323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29651400232167857323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15654276551250000000 * (29651400232167857323 : Int) = (15654276551250000000 : Int) * 1 * (29651400232167857323 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G003082P07AtanMagnitude) = N3.frac (15654276551250000000) (29651400232167857323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G003082P07AtanReduced = N3.frac (15654276551250000000) (29651400232167857323) := rfl
  have hInt14 : (29651400232167857323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29651400232167857323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15654276551250000000 : Int) * 29651400232167857323 = (15654276551250000000 : Int) * 29651400232167857323 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G003082P07AtanMagnitude) = q11EdgeS004G003082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G003082P07AtanIndex_exact : atIdx q11EdgeS004G003082P07AtanReduced = q11EdgeS004G003082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G003082P07AtanReduced = N3.frac (15654276551250000000) (29651400232167857323) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (29651400232167857323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29651400232167857322 rfl
  have hInt12 : (1 : Int) * 29651400232167857323 ≤ (15654276551250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95582812177832142677 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G003082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (29651400232167857323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29651400232167857322 rfl
  have hInt24 : (3 : Int) * 29651400232167857323 ≤ (15654276551250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36280011713496428031 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G003082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (29651400232167857323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29651400232167857322 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (15654276551250000000 : Int) * 8 < (5 : Int) * 29651400232167857323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23022788750839286614 rfl
  have hBridge37 : q11EdgeS004G003082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G003082P07AtanIndex]
theorem q11EdgeS004G003082P07AtanRatio_exact : (q11EdgeS004G003082P07AtanReduced - (q11EdgeS004G003082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G003082P07AtanReduced * ((q11EdgeS004G003082P07AtanIndex : Rat) / 4)) = q11EdgeS004G003082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G003082P07AtanReduced = N3.frac (15654276551250000000) (29651400232167857323) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G003082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G003082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G003082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G003082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29651400232167857323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59302800464335714646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15654276551250000000 : Int) * 2 - (1 : Int) * 29651400232167857323) * (59302800464335714646 : Int) = (1657152870332142677 : Int) * 29651400232167857323 * 2 := rfl
  have hBridge16 : (q11EdgeS004G003082P07AtanReduced - ((q11EdgeS004G003082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1657152870332142677) (59302800464335714646) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29651400232167857323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29651400232167857323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15654276551250000000 : Int) * (1 : Int) * (29651400232167857323 : Int) = (7827138275625000000 : Int) * 29651400232167857323 * 2 := rfl
  have hBridge22 : (q11EdgeS004G003082P07AtanReduced * ((q11EdgeS004G003082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (7827138275625000000) (29651400232167857323) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29651400232167857323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29651400232167857323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 29651400232167857323 + (7827138275625000000 : Int) * 1) * (29651400232167857323 : Int) = (37478538507792857323 : Int) * 1 * 29651400232167857323 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G003082P07AtanReduced * ((q11EdgeS004G003082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (37478538507792857323) (29651400232167857323) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59302800464335714646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (29651400232167857323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74957077015585714646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37478538507792857323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1657152870332142677 : Int) * 29651400232167857323 * (74957077015585714646 : Int) = (1657152870332142677 : Int) * 59302800464335714646 * (37478538507792857323 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082P07AtanReduced - ((q11EdgeS004G003082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082P07AtanReduced * ((q11EdgeS004G003082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1657152870332142677) (74957077015585714646) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G003082P07AtanRatio = N3.frac (1657152870332142677) (74957077015585714646) := rfl
  have hInt35 : (74957077015585714646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (74957077015585714646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1657152870332142677 : Int) * 74957077015585714646 = (1657152870332142677 : Int) * 74957077015585714646 := rfl
  have hBridge38 : ((q11EdgeS004G003082P07AtanReduced - ((q11EdgeS004G003082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082P07AtanReduced * ((q11EdgeS004G003082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G003082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G003082P07AtanDown_exact : rdn q11EdgeS004G003082P07AtanRatio = q11EdgeS004G003082P07AtanDown := by
  have hBridge1 : q11EdgeS004G003082P07AtanRatio = N3.frac (1657152870332142677) (74957077015585714646) := rfl
  have hInt2 : 0 < (74957077015585714646 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24308029641 : Int) * 74957077015585714646 ≤ (1657152870332142677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34987481971012374266 rfl
  have hInt4 : (1657152870332142677 : Int) * 1099511627776 < ((24308029641 : Int)+1) * 74957077015585714646 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39969595044573340379 rfl
  have hBridge5 : (rdn q11EdgeS004G003082P07AtanRatio) = N3.frac (24308029641) 1099511627776 := root129_rdn_cert (24308029641 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082P07AtanDown = N3.frac (24308029641) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24308029641 : Int) * 1099511627776 = (24308029641 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G003082P07AtanRatio) = q11EdgeS004G003082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G003082P07AtanUp_exact : rup q11EdgeS004G003082P07AtanRatio = q11EdgeS004G003082P07AtanUp := by
  have hBridge1 : q11EdgeS004G003082P07AtanRatio = N3.frac (1657152870332142677) (74957077015585714646) := rfl
  have hInt2 : 0 < (74957077015585714646 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24308029642 : Int)-1) * 74957077015585714646 < (1657152870332142677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34987481971012374265 rfl
  have hInt4 : (1657152870332142677 : Int) * 1099511627776 ≤ (24308029642 : Int) * 74957077015585714646 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39969595044573340380 rfl
  have hBridge5 : (rup q11EdgeS004G003082P07AtanRatio) = N3.frac (24308029642) 1099511627776 := root129_rup_cert (24308029642 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082P07AtanUp = N3.frac (12154014821) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24308029642 : Int) * 549755813888 = (12154014821 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G003082P07AtanRatio) = q11EdgeS004G003082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G003082P07AtanH0 : Rat := ((142000611345742135198674467698980136138766388382186041103216037053798856944367669528696936694902215783761034640049900651691 : Rat) / (55 * 2 ^ 400))
def q11EdgeS004G003082P07AtanH1 : Rat := ((117444847159450360511002388468254936642226659215668812032782178101373543109586655525975756283225807 : Rat) / (165 * 2 ^ 320))
def q11EdgeS004G003082P07AtanH2 : Rat := ((19428535078170354329740800970611288549353417352193055173390190500939569611 : Rat) / (55 * 2 ^ 240))
def q11EdgeS004G003082P07AtanH3 : Rat := ((16070408960706361265477317224309411289348486971495 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G003082P07AtanH4 : Rat := ((13292866093015671310468007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G003082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082P07AtanP1 : Rat := ((590880305027734588881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G003082P07AtanP2 : Rat := ((349139534869668669674878984830398088832161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G003082P07AtanP3 : Rat := ((206299674861031200248150569864794956578262111994433102745801841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G003082P07AtanP4 : Rat := ((121898414809008584885697955554230293941211228981275136230160110344953551308827929921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G003082P07AtanP5 : Rat := ((72027372524744311804853053352764463298261330752735970403569974549950568461416278262830388007329213808401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G003082P07AtanP6 : Rat := ((42559555847767188571419091132813613202194442139286401067059494056000626526263543247055715017659725765335183002101950038989281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G003082P07AtanH6_exact : hsum (-q11EdgeS004G003082P07AtanDown ^ 2) 6 0 = q11EdgeS004G003082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G003082P07AtanDown = N3.frac (24308029641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24308029641 : Int) * (24308029641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (590880305027734588881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P07AtanDown ^ 2) = (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) := pow_two q11EdgeS004G003082P07AtanDown
  have hBridge8 : (q11EdgeS004G003082P07AtanDown ^ 2) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P07AtanDown ^ 2)) = N3.frac (-590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G003082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G003082P07AtanH5_exact : hsum (-q11EdgeS004G003082P07AtanDown ^ 2) 5 1 = q11EdgeS004G003082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G003082P07AtanDown = N3.frac (24308029641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24308029641 : Int) * (24308029641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (590880305027734588881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P07AtanDown ^ 2) = (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) := pow_two q11EdgeS004G003082P07AtanDown
  have hBridge8 : (q11EdgeS004G003082P07AtanDown ^ 2) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P07AtanDown ^ 2)) = N3.frac (-590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-590880305027734588881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P07AtanDown ^ 2)) * q11EdgeS004G003082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082P07AtanDown ^ 2)) * q11EdgeS004G003082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082P07AtanDown ^ 2)) * q11EdgeS004G003082P07AtanH6)) = q11EdgeS004G003082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P07AtanDown ^ 2) 5 0 q11EdgeS004G003082P07AtanH6 q11EdgeS004G003082P07AtanH5 q11EdgeS004G003082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7d1111f5b4207c7c : q11EdgeS004G003082P07AtanH4 = N3.frac (13292866093015671310468007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G003082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P07AtanH4_exact : hsum (-q11EdgeS004G003082P07AtanDown ^ 2) 4 2 = q11EdgeS004G003082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G003082P07AtanDown = N3.frac (24308029641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24308029641 : Int) * (24308029641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (590880305027734588881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P07AtanDown ^ 2) = (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) := pow_two q11EdgeS004G003082P07AtanDown
  have hBridge8 : (q11EdgeS004G003082P07AtanDown ^ 2) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P07AtanDown ^ 2)) = N3.frac (-590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P07AtanH4 = N3.frac (13292866093015671310468007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7d1111f5b4207c7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-590880305027734588881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-590880305027734588881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P07AtanDown ^ 2)) * q11EdgeS004G003082P07AtanH5) = N3.frac (-590880305027734588881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-590880305027734588881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292866093015671310468007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082P07AtanDown ^ 2)) * q11EdgeS004G003082P07AtanH5)) = N3.frac (13292866093015671310468007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292866093015671310468007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292866093015671310468007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082P07AtanDown ^ 2)) * q11EdgeS004G003082P07AtanH5)) = q11EdgeS004G003082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P07AtanDown ^ 2) 4 1 q11EdgeS004G003082P07AtanH5 q11EdgeS004G003082P07AtanH4 q11EdgeS004G003082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8b2f2db171ce8268 : q11EdgeS004G003082P07AtanH3 = N3.frac (16070408960706361265477317224309411289348486971495) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G003082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P07AtanH3_exact : hsum (-q11EdgeS004G003082P07AtanDown ^ 2) 3 3 = q11EdgeS004G003082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G003082P07AtanDown = N3.frac (24308029641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24308029641 : Int) * (24308029641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (590880305027734588881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P07AtanDown ^ 2) = (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) := pow_two q11EdgeS004G003082P07AtanDown
  have hBridge8 : (q11EdgeS004G003082P07AtanDown ^ 2) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P07AtanDown ^ 2)) = N3.frac (-590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P07AtanH3 = N3.frac (16070408960706361265477317224309411289348486971495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8b2f2db171ce8268
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P07AtanH4 = N3.frac (13292866093015671310468007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7d1111f5b4207c7c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-590880305027734588881 : Int) * (13292866093015671310468007 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-872721419081547823316562224243132409538714463 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P07AtanDown ^ 2)) * q11EdgeS004G003082P07AtanH4) = N3.frac (-872721419081547823316562224243132409538714463) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-872721419081547823316562224243132409538714463 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16070408960706361265477317224309411289348486971495 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082P07AtanDown ^ 2)) * q11EdgeS004G003082P07AtanH4)) = N3.frac (16070408960706361265477317224309411289348486971495) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16070408960706361265477317224309411289348486971495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16070408960706361265477317224309411289348486971495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082P07AtanDown ^ 2)) * q11EdgeS004G003082P07AtanH4)) = q11EdgeS004G003082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P07AtanDown ^ 2) 3 2 q11EdgeS004G003082P07AtanH4 q11EdgeS004G003082P07AtanH3 q11EdgeS004G003082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_068bb7915b9783da : q11EdgeS004G003082P07AtanH2 = N3.frac (19428535078170354329740800970611288549353417352193055173390190500939569611) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G003082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P07AtanH2_exact : hsum (-q11EdgeS004G003082P07AtanDown ^ 2) 2 4 = q11EdgeS004G003082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G003082P07AtanDown = N3.frac (24308029641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24308029641 : Int) * (24308029641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (590880305027734588881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P07AtanDown ^ 2) = (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) := pow_two q11EdgeS004G003082P07AtanDown
  have hBridge8 : (q11EdgeS004G003082P07AtanDown ^ 2) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P07AtanDown ^ 2)) = N3.frac (-590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P07AtanH2 = N3.frac (19428535078170354329740800970611288549353417352193055173390190500939569611) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_068bb7915b9783da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P07AtanH3 = N3.frac (16070408960706361265477317224309411289348486971495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8b2f2db171ce8268
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-590880305027734588881 : Int) * (16070408960706361265477317224309411289348486971495 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-1356526878374659135094307512163024949781102687750673189495542655849585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P07AtanDown ^ 2)) * q11EdgeS004G003082P07AtanH3) = N3.frac (-1356526878374659135094307512163024949781102687750673189495542655849585) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-1356526878374659135094307512163024949781102687750673189495542655849585 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19428535078170354329740800970611288549353417352193055173390190500939569611 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082P07AtanDown ^ 2)) * q11EdgeS004G003082P07AtanH3)) = N3.frac (19428535078170354329740800970611288549353417352193055173390190500939569611) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19428535078170354329740800970611288549353417352193055173390190500939569611 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19428535078170354329740800970611288549353417352193055173390190500939569611 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082P07AtanDown ^ 2)) * q11EdgeS004G003082P07AtanH3)) = q11EdgeS004G003082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P07AtanDown ^ 2) 2 3 q11EdgeS004G003082P07AtanH3 q11EdgeS004G003082P07AtanH2 q11EdgeS004G003082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_76e190d465d1f579 : q11EdgeS004G003082P07AtanH1 = N3.frac (117444847159450360511002388468254936642226659215668812032782178101373543109586655525975756283225807) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G003082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P07AtanH1_exact : hsum (-q11EdgeS004G003082P07AtanDown ^ 2) 1 5 = q11EdgeS004G003082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G003082P07AtanDown = N3.frac (24308029641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24308029641 : Int) * (24308029641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (590880305027734588881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P07AtanDown ^ 2) = (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) := pow_two q11EdgeS004G003082P07AtanDown
  have hBridge8 : (q11EdgeS004G003082P07AtanDown ^ 2) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P07AtanDown ^ 2)) = N3.frac (-590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P07AtanH1 = N3.frac (117444847159450360511002388468254936642226659215668812032782178101373543109586655525975756283225807) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_76e190d465d1f579
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P07AtanH2 = N3.frac (19428535078170354329740800970611288549353417352193055173390190500939569611) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_068bb7915b9783da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-590880305027734588881 : Int) * (19428535078170354329740800970611288549353417352193055173390190500939569611 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-11479938733231340241268457023476553640696504649030104768370109616180602782858241762386166095291 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P07AtanDown ^ 2)) * q11EdgeS004G003082P07AtanH2) = N3.frac (-11479938733231340241268457023476553640696504649030104768370109616180602782858241762386166095291) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-11479938733231340241268457023476553640696504649030104768370109616180602782858241762386166095291 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117444847159450360511002388468254936642226659215668812032782178101373543109586655525975756283225807 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082P07AtanDown ^ 2)) * q11EdgeS004G003082P07AtanH2)) = N3.frac (117444847159450360511002388468254936642226659215668812032782178101373543109586655525975756283225807) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117444847159450360511002388468254936642226659215668812032782178101373543109586655525975756283225807 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117444847159450360511002388468254936642226659215668812032782178101373543109586655525975756283225807 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082P07AtanDown ^ 2)) * q11EdgeS004G003082P07AtanH2)) = q11EdgeS004G003082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P07AtanDown ^ 2) 1 4 q11EdgeS004G003082P07AtanH2 q11EdgeS004G003082P07AtanH1 q11EdgeS004G003082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_04be5ed51f38ba0e : q11EdgeS004G003082P07AtanH0 = N3.frac (142000611345742135198674467698980136138766388382186041103216037053798856944367669528696936694902215783761034640049900651691) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G003082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P07AtanH0_exact : hsum (-q11EdgeS004G003082P07AtanDown ^ 2) 0 6 = q11EdgeS004G003082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G003082P07AtanDown = N3.frac (24308029641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24308029641 : Int) * (24308029641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (590880305027734588881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P07AtanDown ^ 2) = (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) := pow_two q11EdgeS004G003082P07AtanDown
  have hBridge8 : (q11EdgeS004G003082P07AtanDown ^ 2) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P07AtanDown ^ 2)) = N3.frac (-590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P07AtanH0 = N3.frac (142000611345742135198674467698980136138766388382186041103216037053798856944367669528696936694902215783761034640049900651691) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_04be5ed51f38ba0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P07AtanH1 = N3.frac (117444847159450360511002388468254936642226659215668812032782178101373543109586655525975756283225807) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_76e190d465d1f579
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-590880305027734588881 : Int) * (117444847159450360511002388468254936642226659215668812032782178101373543109586655525975756283225807 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-23131949037837232401086761185516949367430223421252102470227555936762266558596175933557735505364945213639818451211483989 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P07AtanDown ^ 2)) * q11EdgeS004G003082P07AtanH1) = N3.frac (-23131949037837232401086761185516949367430223421252102470227555936762266558596175933557735505364945213639818451211483989) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-23131949037837232401086761185516949367430223421252102470227555936762266558596175933557735505364945213639818451211483989 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142000611345742135198674467698980136138766388382186041103216037053798856944367669528696936694902215783761034640049900651691 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082P07AtanDown ^ 2)) * q11EdgeS004G003082P07AtanH1)) = N3.frac (142000611345742135198674467698980136138766388382186041103216037053798856944367669528696936694902215783761034640049900651691) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142000611345742135198674467698980136138766388382186041103216037053798856944367669528696936694902215783761034640049900651691 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142000611345742135198674467698980136138766388382186041103216037053798856944367669528696936694902215783761034640049900651691 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082P07AtanDown ^ 2)) * q11EdgeS004G003082P07AtanH1)) = q11EdgeS004G003082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P07AtanDown ^ 2) 0 5 q11EdgeS004G003082P07AtanH1 q11EdgeS004G003082P07AtanH0 q11EdgeS004G003082P07AtanH1_exact hBridge33
theorem q11EdgeS004G003082P07AtanP0_exact : (q11EdgeS004G003082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G003082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G003082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c728f1ff34ff0710 : q11EdgeS004G003082P07AtanP1 = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G003082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P07AtanP1_exact : (q11EdgeS004G003082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G003082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G003082P07AtanP1 = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c728f1ff34ff0710
  have hBridge2 : q11EdgeS004G003082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082P07AtanDown = N3.frac (24308029641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24308029641 : Int) * (24308029641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (590880305027734588881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P07AtanDown ^ 2) = (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) := pow_two q11EdgeS004G003082P07AtanDown
  have hBridge10 : (q11EdgeS004G003082P07AtanDown ^ 2) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (590880305027734588881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (590880305027734588881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P07AtanP0 * (q11EdgeS004G003082P07AtanDown ^ 2)) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (590880305027734588881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (590880305027734588881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P07AtanP0 * (q11EdgeS004G003082P07AtanDown ^ 2)) = q11EdgeS004G003082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P07AtanDown ^ 2) 0 q11EdgeS004G003082P07AtanP0 q11EdgeS004G003082P07AtanP1 q11EdgeS004G003082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3322d665c8b74dc5 : q11EdgeS004G003082P07AtanP2 = N3.frac (349139534869668669674878984830398088832161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G003082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P07AtanP2_exact : (q11EdgeS004G003082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G003082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G003082P07AtanP2 = N3.frac (349139534869668669674878984830398088832161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3322d665c8b74dc5
  have hBridge2 : q11EdgeS004G003082P07AtanP1 = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c728f1ff34ff0710
  have hBridge3 : q11EdgeS004G003082P07AtanDown = N3.frac (24308029641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24308029641 : Int) * (24308029641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (590880305027734588881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P07AtanDown ^ 2) = (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) := pow_two q11EdgeS004G003082P07AtanDown
  have hBridge10 : (q11EdgeS004G003082P07AtanDown ^ 2) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (590880305027734588881 : Int) * (590880305027734588881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (349139534869668669674878984830398088832161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P07AtanP1 * (q11EdgeS004G003082P07AtanDown ^ 2)) = N3.frac (349139534869668669674878984830398088832161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (349139534869668669674878984830398088832161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (349139534869668669674878984830398088832161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P07AtanP1 * (q11EdgeS004G003082P07AtanDown ^ 2)) = q11EdgeS004G003082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P07AtanDown ^ 2) 1 q11EdgeS004G003082P07AtanP1 q11EdgeS004G003082P07AtanP2 q11EdgeS004G003082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dd403b86744f5375 : q11EdgeS004G003082P07AtanP3 = N3.frac (206299674861031200248150569864794956578262111994433102745801841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G003082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P07AtanP3_exact : (q11EdgeS004G003082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G003082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G003082P07AtanP3 = N3.frac (206299674861031200248150569864794956578262111994433102745801841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dd403b86744f5375
  have hBridge2 : q11EdgeS004G003082P07AtanP2 = N3.frac (349139534869668669674878984830398088832161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3322d665c8b74dc5
  have hBridge3 : q11EdgeS004G003082P07AtanDown = N3.frac (24308029641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24308029641 : Int) * (24308029641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (590880305027734588881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P07AtanDown ^ 2) = (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) := pow_two q11EdgeS004G003082P07AtanDown
  have hBridge10 : (q11EdgeS004G003082P07AtanDown ^ 2) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (349139534869668669674878984830398088832161 : Int) * (590880305027734588881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (206299674861031200248150569864794956578262111994433102745801841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P07AtanP2 * (q11EdgeS004G003082P07AtanDown ^ 2)) = N3.frac (206299674861031200248150569864794956578262111994433102745801841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (206299674861031200248150569864794956578262111994433102745801841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (206299674861031200248150569864794956578262111994433102745801841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P07AtanP2 * (q11EdgeS004G003082P07AtanDown ^ 2)) = q11EdgeS004G003082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P07AtanDown ^ 2) 2 q11EdgeS004G003082P07AtanP2 q11EdgeS004G003082P07AtanP3 q11EdgeS004G003082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_101cc5afbcf2a922 : q11EdgeS004G003082P07AtanP4 = N3.frac (121898414809008584885697955554230293941211228981275136230160110344953551308827929921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G003082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P07AtanP4_exact : (q11EdgeS004G003082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G003082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G003082P07AtanP4 = N3.frac (121898414809008584885697955554230293941211228981275136230160110344953551308827929921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_101cc5afbcf2a922
  have hBridge2 : q11EdgeS004G003082P07AtanP3 = N3.frac (206299674861031200248150569864794956578262111994433102745801841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dd403b86744f5375
  have hBridge3 : q11EdgeS004G003082P07AtanDown = N3.frac (24308029641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24308029641 : Int) * (24308029641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (590880305027734588881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P07AtanDown ^ 2) = (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) := pow_two q11EdgeS004G003082P07AtanDown
  have hBridge10 : (q11EdgeS004G003082P07AtanDown ^ 2) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (206299674861031200248150569864794956578262111994433102745801841 : Int) * (590880305027734588881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (121898414809008584885697955554230293941211228981275136230160110344953551308827929921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P07AtanP3 * (q11EdgeS004G003082P07AtanDown ^ 2)) = N3.frac (121898414809008584885697955554230293941211228981275136230160110344953551308827929921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121898414809008584885697955554230293941211228981275136230160110344953551308827929921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (121898414809008584885697955554230293941211228981275136230160110344953551308827929921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P07AtanP3 * (q11EdgeS004G003082P07AtanDown ^ 2)) = q11EdgeS004G003082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P07AtanDown ^ 2) 3 q11EdgeS004G003082P07AtanP3 q11EdgeS004G003082P07AtanP4 q11EdgeS004G003082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fe659ef37915f288 : q11EdgeS004G003082P07AtanP5 = N3.frac (72027372524744311804853053352764463298261330752735970403569974549950568461416278262830388007329213808401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G003082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P07AtanP5_exact : (q11EdgeS004G003082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G003082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G003082P07AtanP5 = N3.frac (72027372524744311804853053352764463298261330752735970403569974549950568461416278262830388007329213808401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fe659ef37915f288
  have hBridge2 : q11EdgeS004G003082P07AtanP4 = N3.frac (121898414809008584885697955554230293941211228981275136230160110344953551308827929921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_101cc5afbcf2a922
  have hBridge3 : q11EdgeS004G003082P07AtanDown = N3.frac (24308029641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24308029641 : Int) * (24308029641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (590880305027734588881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P07AtanDown ^ 2) = (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) := pow_two q11EdgeS004G003082P07AtanDown
  have hBridge10 : (q11EdgeS004G003082P07AtanDown ^ 2) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121898414809008584885697955554230293941211228981275136230160110344953551308827929921 : Int) * (590880305027734588881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (72027372524744311804853053352764463298261330752735970403569974549950568461416278262830388007329213808401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P07AtanP4 * (q11EdgeS004G003082P07AtanDown ^ 2)) = N3.frac (72027372524744311804853053352764463298261330752735970403569974549950568461416278262830388007329213808401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72027372524744311804853053352764463298261330752735970403569974549950568461416278262830388007329213808401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (72027372524744311804853053352764463298261330752735970403569974549950568461416278262830388007329213808401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P07AtanP4 * (q11EdgeS004G003082P07AtanDown ^ 2)) = q11EdgeS004G003082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P07AtanDown ^ 2) 4 q11EdgeS004G003082P07AtanP4 q11EdgeS004G003082P07AtanP5 q11EdgeS004G003082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b1afbdd0d51db71b : q11EdgeS004G003082P07AtanP6 = N3.frac (42559555847767188571419091132813613202194442139286401067059494056000626526263543247055715017659725765335183002101950038989281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G003082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P07AtanP6_exact : (q11EdgeS004G003082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G003082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G003082P07AtanP6 = N3.frac (42559555847767188571419091132813613202194442139286401067059494056000626526263543247055715017659725765335183002101950038989281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b1afbdd0d51db71b
  have hBridge2 : q11EdgeS004G003082P07AtanP5 = N3.frac (72027372524744311804853053352764463298261330752735970403569974549950568461416278262830388007329213808401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fe659ef37915f288
  have hBridge3 : q11EdgeS004G003082P07AtanDown = N3.frac (24308029641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24308029641 : Int) * (24308029641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (590880305027734588881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P07AtanDown ^ 2) = (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanDown) := pow_two q11EdgeS004G003082P07AtanDown
  have hBridge10 : (q11EdgeS004G003082P07AtanDown ^ 2) = N3.frac (590880305027734588881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72027372524744311804853053352764463298261330752735970403569974549950568461416278262830388007329213808401 : Int) * (590880305027734588881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (42559555847767188571419091132813613202194442139286401067059494056000626526263543247055715017659725765335183002101950038989281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P07AtanP5 * (q11EdgeS004G003082P07AtanDown ^ 2)) = N3.frac (42559555847767188571419091132813613202194442139286401067059494056000626526263543247055715017659725765335183002101950038989281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42559555847767188571419091132813613202194442139286401067059494056000626526263543247055715017659725765335183002101950038989281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (42559555847767188571419091132813613202194442139286401067059494056000626526263543247055715017659725765335183002101950038989281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P07AtanP5 * (q11EdgeS004G003082P07AtanDown ^ 2)) = q11EdgeS004G003082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P07AtanDown ^ 2) 5 q11EdgeS004G003082P07AtanP5 q11EdgeS004G003082P07AtanP6 q11EdgeS004G003082P07AtanP5_exact hBridge19
def q11EdgeS004G003082P07AtanSeries : QI := ⟨((54247905746636233053324364953876533207582532270254415954511782263987755702302810874476885110263251938675430956239338325487700901569574887132464094112712887473 : Rat) / (715 * 2 ^ 520)), ((54247905748868283266914098683270460394265388267260532120036434293686448590084844250857627448435919160530810443347663940998633531198498082096836998411930956623 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS004G003082P07AtanShifted : QI := ⟨((113689014043326411416164866236914999610976757787962422477321494124214376660774927157416990654571965985792425858514780112123398993067162724373258996266606324383940561833976801 : Rat) / (68187713623046875 * 2 ^ 520)), ((22737802808707855262512375005441368989574137368686343485956136806057397208902890286506583365484654756844939840866560675190245977144151874741302266458542760873511196151167187 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS004G003082P07AtanPositive : QI := ⟨((50790365376881023880258953971909102302265331881891201142259045183379482645651718134473118055784828898668319924205988830873973754474045253535217644584679284026440929982629677 : Rat) / (13637542724609375 * 2 ^ 520)), ((253951826884617984298862015792160227566750303781541167360671865354430418274238391611575884283990123445144642024854478154379141654599425642395135728164657928132385017448209439 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G003082P07AtanValue : QI := ⟨((1193018818391 : Rat) / 1099511627776), ((1193018818393 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2cf35c02ec0a8d02 : q11EdgeS004G003082P07AtanSeries.lo = N3.frac (54247905746636233053324364953876533207582532270254415954511782263987755702302810874476885110263251938675430956239338325487700901569574887132464094112712887473) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af4ebd026d339b89 : q11EdgeS004G003082P07AtanSeries.hi = N3.frac (54247905748868283266914098683270460394265388267260532120036434293686448590084844250857627448435919160530810443347663940998633531198498082096836998411930956623) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P07AtanSeries_exact : atser q11EdgeS004G003082P07AtanRatio = q11EdgeS004G003082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G003082P07AtanRatio q11EdgeS004G003082P07AtanDown q11EdgeS004G003082P07AtanUp q11EdgeS004G003082P07AtanH0 q11EdgeS004G003082P07AtanP6 q11EdgeS004G003082P07AtanSeries
    q11EdgeS004G003082P07AtanDown_exact q11EdgeS004G003082P07AtanUp_exact q11EdgeS004G003082P07AtanH0_exact q11EdgeS004G003082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P07AtanDown = N3.frac (24308029641) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G003082P07AtanUp = N3.frac (12154014821) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G003082P07AtanH0 = N3.frac (142000611345742135198674467698980136138766388382186041103216037053798856944367669528696936694902215783761034640049900651691) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_04be5ed51f38ba0e
  have hBridge7 : q11EdgeS004G003082P07AtanP6 = N3.frac (42559555847767188571419091132813613202194442139286401067059494056000626526263543247055715017659725765335183002101950038989281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b1afbdd0d51db71b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24308029641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24308029641 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G003082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (24308029641 : Int) * (142000611345742135198674467698980136138766388382186041103216037053798856944367669528696936694902215783761034640049900651691 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (3451755069632420721552008384736706214731348657968696323513419769130296926255607998905657637285583634868241276491160750760410044772931 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanH0) = N3.frac (3451755069632420721552008384736706214731348657968696323513419769130296926255607998905657637285583634868241276491160750760410044772931) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24308029641 : Int) * (42559555847767188571419091132813613202194442139286401067059494056000626526263543247055715017659725765335183002101950038989281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1034538945055319703461291712689713577447251425767233287726296210223726543514985074227115706627721452355699038715253566851652548229278121 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanP6) = N3.frac (1034538945055319703461291712689713577447251425767233287726296210223726543514985074227115706627721452355699038715253566851652548229278121) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1034538945055319703461291712689713577447251425767233287726296210223726543514985074227115706627721452355699038715253566851652548229278121 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1034538945055319703461291712689713577447251425767233287726296210223726543514985074227115706627721452355699038715253566851652548229278121 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanP6) / (13 : Rat)) = N3.frac (1034538945055319703461291712689713577447251425767233287726296210223726543514985074227115706627721452355699038715253566851652548229278121) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((3451755069632420721552008384736706214731348657968696323513419769130296926255607998905657637285583634868241276491160750760410044772931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1034538945055319703461291712689713577447251425767233287726296210223726543514985074227115706627721452355699038715253566851652548229278121 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (54247905746636233053324364953876533207582532270254415954511782263987755702302810874476885110263251938675430956239338325487700901569574887132464094112712887473 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanH0) - ((q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanP6) / (13 : Rat))) = N3.frac (54247905746636233053324364953876533207582532270254415954511782263987755702302810874476885110263251938675430956239338325487700901569574887132464094112712887473) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((3451755069632420721552008384736706214731348657968696323513419769130296926255607998905657637285583634868241276491160750760410044772931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1034538945055319703461291712689713577447251425767233287726296210223726543514985074227115706627721452355699038715253566851652548229278121 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (54247905746636233053438164237832618374963274358650284448030979920822151363952703457601495030049900296840413683968387685246827795828252779486145874417933480783 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanH0) + ((q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanP6) / (13 : Rat))) = N3.frac (54247905746636233053438164237832618374963274358650284448030979920822151363952703457601495030049900296840413683968387685246827795828252779486145874417933480783) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12154014821 : Int) * 1099511627776 - (24308029641 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G003082P07AtanUp - q11EdgeS004G003082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((54247905746636233053438164237832618374963274358650284448030979920822151363952703457601495030049900296840413683968387685246827795828252779486145874417933480783 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (54247905748868283266914098683270460394265388267260532120036434293686448590084844250857627448435919160530810443347663940998633531198498082096836998411930956623 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanH0) + ((q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G003082P07AtanUp - q11EdgeS004G003082P07AtanDown)) = N3.frac (54247905748868283266914098683270460394265388267260532120036434293686448590084844250857627448435919160530810443347663940998633531198498082096836998411930956623) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G003082P07AtanSeries.lo = N3.frac (54247905746636233053324364953876533207582532270254415954511782263987755702302810874476885110263251938675430956239338325487700901569574887132464094112712887473) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2cf35c02ec0a8d02
  have hBridge52 : q11EdgeS004G003082P07AtanSeries.hi = N3.frac (54247905748868283266914098683270460394265388267260532120036434293686448590084844250857627448435919160530810443347663940998633531198498082096836998411930956623) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af4ebd026d339b89
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (54247905746636233053324364953876533207582532270254415954511782263987755702302810874476885110263251938675430956239338325487700901569574887132464094112712887473 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (54247905746636233053324364953876533207582532270254415954511782263987755702302810874476885110263251938675430956239338325487700901569574887132464094112712887473 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanH0) - ((q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanP6) / (13 : Rat))) = q11EdgeS004G003082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (54247905748868283266914098683270460394265388267260532120036434293686448590084844250857627448435919160530810443347663940998633531198498082096836998411930956623 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (54247905748868283266914098683270460394265388267260532120036434293686448590084844250857627448435919160530810443347663940998633531198498082096836998411930956623 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanH0) + ((q11EdgeS004G003082P07AtanDown * q11EdgeS004G003082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G003082P07AtanUp - q11EdgeS004G003082P07AtanDown)) = q11EdgeS004G003082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fe20ef6dc04e2528 : q11EdgeS004G003082P07AtanShifted.lo = N3.frac (113689014043326411416164866236914999610976757787962422477321494124214376660774927157416990654571965985792425858514780112123398993067162724373258996266606324383940561833976801) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45cd967d2a5c47cf : q11EdgeS004G003082P07AtanShifted.hi = N3.frac (22737802808707855262512375005441368989574137368686343485956136806057397208902890286506583365484654756844939840866560675190245977144151874741302266458542760873511196151167187) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P07AtanShifted_exact : atanS q11EdgeS004G003082P07AtanReduced = q11EdgeS004G003082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G003082P07AtanReduced q11EdgeS004G003082P07AtanRatio q11EdgeS004G003082P07AtanIndex q11EdgeS004G003082P07AtanSeries q11EdgeS004G003082P07AtanShifted
    q11EdgeS004G003082P07AtanIndex_exact q11EdgeS004G003082P07AtanRatio_exact q11EdgeS004G003082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G003082P07AtanSeries.lo = N3.frac (54247905746636233053324364953876533207582532270254415954511782263987755702302810874476885110263251938675430956239338325487700901569574887132464094112712887473) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2cf35c02ec0a8d02
  have hBridge9 : q11EdgeS004G003082P07AtanSeries.hi = N3.frac (54247905748868283266914098683270460394265388267260532120036434293686448590084844250857627448435919160530810443347663940998633531198498082096836998411930956623) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af4ebd026d339b89
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((463647609000806116214 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (54247905746636233053324364953876533207582532270254415954511782263987755702302810874476885110263251938675430956239338325487700901569574887132464094112712887473 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (113689014043326411416164866236914999610976757787962422477321494124214376660774927157416990654571965985792425858514780112123398993067162724373258996266606324383940561833976801 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G003082P07AtanSeries.lo) = N3.frac (113689014043326411416164866236914999610976757787962422477321494124214376660774927157416990654571965985792425858514780112123398993067162724373258996266606324383940561833976801) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : ((463647609000806116215 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (54247905748868283266914098683270460394265388267260532120036434293686448590084844250857627448435919160530810443347663940998633531198498082096836998411930956623 : Int) * 1000000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (22737802808707855262512375005441368989574137368686343485956136806057397208902890286506583365484654756844939840866560675190245977144151874741302266458542760873511196151167187 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G003082P07AtanSeries.hi) = N3.frac (22737802808707855262512375005441368989574137368686343485956136806057397208902890286506583365484654756844939840866560675190245977144151874741302266458542760873511196151167187) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G003082P07AtanShifted.lo = N3.frac (113689014043326411416164866236914999610976757787962422477321494124214376660774927157416990654571965985792425858514780112123398993067162724373258996266606324383940561833976801) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe20ef6dc04e2528
  have hBridge21 : q11EdgeS004G003082P07AtanShifted.hi = N3.frac (22737802808707855262512375005441368989574137368686343485956136806057397208902890286506583365484654756844939840866560675190245977144151874741302266458542760873511196151167187) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45cd967d2a5c47cf
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (113689014043326411416164866236914999610976757787962422477321494124214376660774927157416990654571965985792425858514780112123398993067162724373258996266606324383940561833976801 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (113689014043326411416164866236914999610976757787962422477321494124214376660774927157416990654571965985792425858514780112123398993067162724373258996266606324383940561833976801 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G003082P07AtanSeries.lo) = q11EdgeS004G003082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt27 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt28 : (22737802808707855262512375005441368989574137368686343485956136806057397208902890286506583365484654756844939840866560675190245977144151874741302266458542760873511196151167187 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (22737802808707855262512375005441368989574137368686343485956136806057397208902890286506583365484654756844939840866560675190245977144151874741302266458542760873511196151167187 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G003082P07AtanSeries.hi) = q11EdgeS004G003082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G003082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7887bba693ec6e4e : q11EdgeS004G003082P07AtanPositive.lo = N3.frac (50790365376881023880258953971909102302265331881891201142259045183379482645651718134473118055784828898668319924205988830873973754474045253535217644584679284026440929982629677) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d2fc1dd6267cbc5 : q11EdgeS004G003082P07AtanPositive.hi = N3.frac (253951826884617984298862015792160227566750303781541167360671865354430418274238391611575884283990123445144642024854478154379141654599425642395135728164657928132385017448209439) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P07AtanPositive_exact : atanP q11EdgeS004G003082P07AtanMagnitude = q11EdgeS004G003082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G003082P07AtanMagnitude q11EdgeS004G003082P07AtanReduced q11EdgeS004G003082P07AtanShifted q11EdgeS004G003082P07AtanPositive
    q11EdgeS004G003082P07AtanReduced_exact q11EdgeS004G003082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P07AtanMagnitude = N3.frac (29651400232167857323) (15654276551250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15654276551250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654276551249999999 rfl
  have hInt7 : (1 : Int) * 15654276551250000000 < (29651400232167857323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13997123680917857322 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G003082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G003082P07AtanShifted.lo = N3.frac (113689014043326411416164866236914999610976757787962422477321494124214376660774927157416990654571965985792425858514780112123398993067162724373258996266606324383940561833976801) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe20ef6dc04e2528
  have hBridge24 : q11EdgeS004G003082P07AtanShifted.hi = N3.frac (22737802808707855262512375005441368989574137368686343485956136806057397208902890286506583365484654756844939840866560675190245977144151874741302266458542760873511196151167187) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45cd967d2a5c47cf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) - (22737802808707855262512375005441368989574137368686343485956136806057397208902890286506583365484654756844939840866560675190245977144151874741302266458542760873511196151167187 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (50790365376881023880258953971909102302265331881891201142259045183379482645651718134473118055784828898668319924205988830873973754474045253535217644584679284026440929982629677 : Int) * 100000000000000000000 * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082P07AtanShifted.hi) = N3.frac (50790365376881023880258953971909102302265331881891201142259045183379482645651718134473118055784828898668319924205988830873973754474045253535217644584679284026440929982629677) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (113689014043326411416164866236914999610976757787962422477321494124214376660774927157416990654571965985792425858514780112123398993067162724373258996266606324383940561833976801 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (253951826884617984298862015792160227566750303781541167360671865354430418274238391611575884283990123445144642024854478154379141654599425642395135728164657928132385017448209439 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082P07AtanShifted.lo) = N3.frac (253951826884617984298862015792160227566750303781541167360671865354430418274238391611575884283990123445144642024854478154379141654599425642395135728164657928132385017448209439) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G003082P07AtanPositive.lo = N3.frac (50790365376881023880258953971909102302265331881891201142259045183379482645651718134473118055784828898668319924205988830873973754474045253535217644584679284026440929982629677) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7887bba693ec6e4e
  have hBridge46 : q11EdgeS004G003082P07AtanPositive.hi = N3.frac (253951826884617984298862015792160227566750303781541167360671865354430418274238391611575884283990123445144642024854478154379141654599425642395135728164657928132385017448209439) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d2fc1dd6267cbc5
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (50790365376881023880258953971909102302265331881891201142259045183379482645651718134473118055784828898668319924205988830873973754474045253535217644584679284026440929982629677 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (50790365376881023880258953971909102302265331881891201142259045183379482645651718134473118055784828898668319924205988830873973754474045253535217644584679284026440929982629677 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082P07AtanShifted.hi) = q11EdgeS004G003082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (253951826884617984298862015792160227566750303781541167360671865354430418274238391611575884283990123445144642024854478154379141654599425642395135728164657928132385017448209439 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (253951826884617984298862015792160227566750303781541167360671865354430418274238391611575884283990123445144642024854478154379141654599425642395135728164657928132385017448209439 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082P07AtanShifted.lo) = q11EdgeS004G003082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G003082P07AtanValue_exact : atanI q11EdgeS004G003082P07AtanArgument = q11EdgeS004G003082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G003082P07AtanArgument q11EdgeS004G003082P07AtanMagnitude q11EdgeS004G003082P07AtanPositive q11EdgeS004G003082P07AtanValue
    q11EdgeS004G003082P07AtanMagnitude_exact q11EdgeS004G003082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P07AtanArgument = N3.frac (29651400232167857323) (15654276551250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15654276551250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654276551249999999 rfl
  have hInt7 : (0 : Int) * 15654276551250000000 ≤ (29651400232167857323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29651400232167857323 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G003082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082P07AtanPositive.lo = N3.frac (50790365376881023880258953971909102302265331881891201142259045183379482645651718134473118055784828898668319924205988830873973754474045253535217644584679284026440929982629677) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7887bba693ec6e4e
  have hBridge10 : q11EdgeS004G003082P07AtanPositive.hi = N3.frac (253951826884617984298862015792160227566750303781541167360671865354430418274238391611575884283990123445144642024854478154379141654599425642395135728164657928132385017448209439) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d2fc1dd6267cbc5
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1193018818391 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (50790365376881023880258953971909102302265331881891201142259045183379482645651718134473118055784828898668319924205988830873973754474045253535217644584679284026440929982629677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20577419054085560025808226721713746020751402087601242365350292166578652444554561555330537018871647146951603705893551774501365242536796170545802991117873549112399563275108352 rfl
  have hInt13 : (50790365376881023880258953971909102302265331881891201142259045183379482645651718134473118055784828898668319924205988830873973754474045253535217644584679284026440929982629677 : Int) * 1099511627776 < ((1193018818391 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26232066638829268715380385942920921855946579170814584124260774397196060844032284579500225301388782300306075877130557240930441526069364950116794953410203250887600436724891647 rfl
  have hBridge14 : (rdn q11EdgeS004G003082P07AtanPositive.lo) = N3.frac (1193018818391) 1099511627776 := root129_rdn_cert (1193018818391 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1193018818393 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (253951826884617984298862015792160227566750303781541167360671865354430418274238391611575884283990123445144642024854478154379141654599425642395135728164657928132385017448209439 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 102887096826387734213619728236288447549764604548124883049247575844092351267402562588127781068973492076734926849199239629349940384234480409507357493919746155634922051457777663 rfl
  have hInt17 : (253951826884617984298862015792160227566750303781541167360671865354430418274238391611575884283990123445144642024854478154379141654599425642395135728164657928132385017448209439 : Int) * 1099511627776 ≤ (1193018818393 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 131160331638186409492323335086884891833725301743954249398807756974781215175531668086026030532328655159553471065921305447809093458796325193805632228720637844365077948542222336 rfl
  have hBridge18 : (rup q11EdgeS004G003082P07AtanPositive.hi) = N3.frac (1193018818393) 1099511627776 := root129_rup_cert (1193018818393 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G003082P07AtanValue.lo = N3.frac (1193018818391) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G003082P07AtanValue.hi = N3.frac (1193018818393) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193018818391 : Int) * 1099511627776 = (1193018818391 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G003082P07AtanPositive.lo) = q11EdgeS004G003082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1193018818393 : Int) * 1099511627776 = (1193018818393 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G003082P07AtanPositive.hi) = q11EdgeS004G003082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G003082P07 : EV := ⟨⟨((-249584875265 : Rat) / 1099511627776), ((-124792437629 : Rat) / 549755813888)⟩, ⟨((486996744247 : Rat) / 2199023255552), ((486996744257 : Rat) / 2199023255552)⟩, ⟨((1193018818391 : Rat) / 1099511627776), ((1193018818393 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G003082P07AtU_exact : edge q11EdgeS004G003082P07U q11EdgeS004G003082Y = q11EdgeS004G003082P07 := by
  refine q11Edge082_exact q11EdgeS004G003082P07U q11EdgeS004G003082Y q11EdgeS004G003082P07LogArgument q11EdgeS004G003082P07AtanArgument q11EdgeS004G003082P07LogValue q11EdgeS004G003082P07AtanValue q11EdgeS004G003082P07
    q11EdgeS004G003082P07LogArgument_exact q11EdgeS004G003082P07AtanArgument_exact q11EdgeS004G003082P07LogValue_exact q11EdgeS004G003082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P07U = N3.frac (29651400232167857323) (26869196806643775625) := rfl
  have hBridge5 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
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
  have hInt17 : 0 < (26869196806643775625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26869196806643775624 rfl
  have hInt18 : (0 : Int) * 26869196806643775625 ≤ (29651400232167857323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29651400232167857323 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G003082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42990714890630041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42990714890630040 rfl
  have hInt22 : (0 : Int) * 42990714890630041 ≤ (25046842482000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25046842482000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G003082P07LogValue.lo = N3.frac (486996744247) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G003082P07LogValue.hi = N3.frac (486996744257) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (486996744247 : Int) * (2199023255552 : Int) = (486996744247 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P07LogValue.lo) = N3.frac (486996744247) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (486996744257 : Int) * (2199023255552 : Int) = (486996744257 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P07LogValue.hi) = N3.frac (486996744257) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G003082P07AtanValue.lo = N3.frac (1193018818391) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G003082P07AtanValue.hi = N3.frac (1193018818393) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((486996744247 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1712026511305 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1712026511305) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (26869196806643775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11817197727162639547528904704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29651400232167857323 : Int) * (-1712026511305 : Int) * (11817197727162639547528904704000 : Int) = (-10152796658957320761970537307303 : Int) * 26869196806643775625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P07LogValue.lo) - (1 : Rat))) = N3.frac (-10152796658957320761970537307303) (11817197727162639547528904704000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25046842482000000 : Int) * (1193018818391 : Int) * (369287428973832485860278272 : Int) = (233448081424227669425484375 : Int) * 42990714890630041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G003082Y * q11EdgeS004G003082P07AtanValue.lo) = N3.frac (233448081424227669425484375) (369287428973832485860278272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11817197727162639547528904704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11817197727162639547528904704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10152796658957320761970537307303 : Int) * 369287428973832485860278272 + (233448081424227669425484375 : Int) * 11817197727162639547528904704000) * (11817197727162639547528904704000 : Int) = (-2682458053382035340355037307303 : Int) * 11817197727162639547528904704000 * 369287428973832485860278272 := rfl
  have hBridge57 : ((q11EdgeS004G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P07AtanValue.lo)) = N3.frac (-2682458053382035340355037307303) (11817197727162639547528904704000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((486996744257 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1712026511295 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1712026511295) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (26869196806643775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11817197727162639547528904704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29651400232167857323 : Int) * (-1712026511295 : Int) * (11817197727162639547528904704000 : Int) = (-10152796658898017961506201592657 : Int) * 26869196806643775625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P07LogValue.hi) - (1 : Rat))) = N3.frac (-10152796658898017961506201592657) (11817197727162639547528904704000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25046842482000000 : Int) * (1193018818393 : Int) * (369287428973832485860278272 : Int) = (233448081424619026339265625 : Int) * 42990714890630041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G003082Y * q11EdgeS004G003082P07AtanValue.hi) = N3.frac (233448081424619026339265625) (369287428973832485860278272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11817197727162639547528904704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11817197727162639547528904704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10152796658898017961506201592657 : Int) * 369287428973832485860278272 + (233448081424619026339265625 : Int) * 11817197727162639547528904704000) * (11817197727162639547528904704000 : Int) = (-2682458053310209118649701592657 : Int) * 11817197727162639547528904704000 * 369287428973832485860278272 := rfl
  have hBridge77 : ((q11EdgeS004G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P07AtanValue.hi)) = N3.frac (-2682458053310209118649701592657) (11817197727162639547528904704000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11817197727162639547528904704000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-249584875265 : Int) * 11817197727162639547528904704000 ≤ (-2682458053382035340355037307303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 806914768432468015982284111872 rfl
  have hInt80 : (-2682458053382035340355037307303 : Int) * 1099511627776 < ((-249584875265 : Int)+1) * 11817197727162639547528904704000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11010282958730171531546620592127 rfl
  have hBridge81 : (rdn ((q11EdgeS004G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P07AtanValue.lo))) = N3.frac (-249584875265) 1099511627776 := root129_rdn_cert (-249584875265 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11817197727162639547528904704000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-249584875258 : Int)-1) * 11817197727162639547528904704000 < (-2682458053310209118649701592657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8877494349690164965780559495167 rfl
  have hInt84 : (-2682458053310209118649701592657 : Int) * 1099511627776 ≤ (-249584875258 : Int) * 11817197727162639547528904704000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2939703377472474581748345208832 rfl
  have hBridge85 : (rup ((q11EdgeS004G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P07AtanValue.hi))) = N3.frac (-249584875258) 1099511627776 := root129_rup_cert (-249584875258 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G003082P07.g.lo = N3.frac (-249584875265) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-249584875265 : Int) * 1099511627776 = (-249584875265 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P07AtanValue.lo))) = q11EdgeS004G003082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G003082P07.g.hi = N3.frac (-124792437629) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-249584875258 : Int) * 549755813888 = (-124792437629 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P07AtanValue.hi))) = q11EdgeS004G003082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G003082P07.l.lo = N3.frac (486996744247) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (486996744247 : Int) * 2199023255552 = (486996744247 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P07LogValue.lo) = q11EdgeS004G003082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G003082P07.l.hi = N3.frac (486996744257) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (486996744257 : Int) * 2199023255552 = (486996744257 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P07LogValue.hi) = q11EdgeS004G003082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G003082P07.a.lo = N3.frac (1193018818391) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1193018818391 : Int) * 1099511627776 = (1193018818391 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G003082P07AtanValue.lo = q11EdgeS004G003082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G003082P07.a.hi = N3.frac (1193018818393) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1193018818393 : Int) * 1099511627776 = (1193018818393 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G003082P07AtanValue.hi = q11EdgeS004G003082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G003082P07_exact : edge (q11EdgeS004G003082X - pinnedEdge 7) q11EdgeS004G003082Y = q11EdgeS004G003082P07 := by
  rw [q11EdgeS004G003082P07U_exact]
  exact q11EdgeS004G003082P07AtU_exact

end Li2Lean.P0.Q11Data
end
