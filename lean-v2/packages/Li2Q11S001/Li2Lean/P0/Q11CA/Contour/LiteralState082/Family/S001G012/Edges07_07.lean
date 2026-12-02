/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G012.Coordinates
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
def q11EdgeS001G012082P07U : Rat := ((799581321371813113387 : Rat) / 626014490768653455625)
def q11EdgeS001G012082P07LogArgument : Rat := ((642655346386629423524359542240534118611769 : Rat) / 391894142652336502610472147344253844140625)
def q11EdgeS001G012082P07AtanArgument : Rat := ((799581321371813113387 : Rat) / 57663306356250000000)
theorem q11EdgeS001G012082P07U_exact : q11EdgeS001G012082X - pinnedEdge 7 = q11EdgeS001G012082P07U := by
  have hBridge1 : q11EdgeS001G012082X = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (626014490768653455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030780987892386007721 : Int) * 32 - (36 : Int) * 5008115926149227645000) * (626014490768653455625 : Int) = (799581321371813113387 : Int) * 5008115926149227645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G012082X - pinnedEdge 7) = N3.frac (799581321371813113387) (626014490768653455625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G012082P07U = N3.frac (799581321371813113387) (626014490768653455625) := rfl
  have hInt9 : (626014490768653455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (626014490768653455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (799581321371813113387 : Int) * 626014490768653455625 = (799581321371813113387 : Int) * 626014490768653455625 := rfl
  have hBridge12 : (q11EdgeS001G012082X - pinnedEdge 7) = q11EdgeS001G012082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G012082P07LogArgument_exact : q11EdgeS001G012082P07U ^ 2 + q11EdgeS001G012082Y ^ 2 = q11EdgeS001G012082P07LogArgument := by
  have hBridge1 : q11EdgeS001G012082P07U = N3.frac (799581321371813113387) (626014490768653455625) := rfl
  have hInt2 : (626014490768653455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (626014490768653455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391894142652336502610472147344253844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (799581321371813113387 : Int) * (799581321371813113387 : Int) * (391894142652336502610472147344253844140625 : Int) = (639330289486694681872445479740534118611769 : Int) * 626014490768653455625 * 626014490768653455625 := rfl
  have hBridge6 : (q11EdgeS001G012082P07U * q11EdgeS001G012082P07U) = N3.frac (639330289486694681872445479740534118611769) (391894142652336502610472147344253844140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P07U ^ 2) = (q11EdgeS001G012082P07U * q11EdgeS001G012082P07U) := pow_two q11EdgeS001G012082P07U
  have hBridge8 : (q11EdgeS001G012082P07U ^ 2) = N3.frac (639330289486694681872445479740534118611769) (391894142652336502610472147344253844140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt10 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003249005189981446682808697201289841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (92261290170000000 : Int) * (92261290170000000 : Int) * (1003249005189981446682808697201289841 : Int) = (8512145663832938628900000000000000 : Int) * 1001623185229845529 * 1001623185229845529 := rfl
  have hBridge14 : (q11EdgeS001G012082Y * q11EdgeS001G012082Y) = N3.frac (8512145663832938628900000000000000) (1003249005189981446682808697201289841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G012082Y ^ 2) = (q11EdgeS001G012082Y * q11EdgeS001G012082Y) := pow_two q11EdgeS001G012082Y
  have hBridge16 : (q11EdgeS001G012082Y ^ 2) = N3.frac (8512145663832938628900000000000000) (1003249005189981446682808697201289841) := hBridge15.trans hBridge14
  have hInt17 : (391894142652336502610472147344253844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003249005189981446682808697201289841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391894142652336502610472147344253844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((639330289486694681872445479740534118611769 : Int) * 1003249005189981446682808697201289841 + (8512145663832938628900000000000000 : Int) * 391894142652336502610472147344253844140625) * (391894142652336502610472147344253844140625 : Int) = (642655346386629423524359542240534118611769 : Int) * 391894142652336502610472147344253844140625 * 1003249005189981446682808697201289841 := rfl
  have hBridge21 : ((q11EdgeS001G012082P07U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = N3.frac (642655346386629423524359542240534118611769) (391894142652336502610472147344253844140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G012082P07LogArgument = N3.frac (642655346386629423524359542240534118611769) (391894142652336502610472147344253844140625) := rfl
  have hInt23 : (391894142652336502610472147344253844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391894142652336502610472147344253844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (642655346386629423524359542240534118611769 : Int) * 391894142652336502610472147344253844140625 = (642655346386629423524359542240534118611769 : Int) * 391894142652336502610472147344253844140625 := rfl
  have hBridge26 : ((q11EdgeS001G012082P07U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = q11EdgeS001G012082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G012082P07AtanArgument_exact : q11EdgeS001G012082P07U / q11EdgeS001G012082Y = q11EdgeS001G012082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G012082P07U = N3.frac (799581321371813113387) (626014490768653455625) := rfl
  have hBridge2 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt3 : (626014490768653455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57663306356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92261290170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (799581321371813113387 : Int) * 1001623185229845529 * (57663306356250000000 : Int) = (799581321371813113387 : Int) * 626014490768653455625 * (92261290170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G012082P07U / q11EdgeS001G012082Y) = N3.frac (799581321371813113387) (57663306356250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G012082P07AtanArgument = N3.frac (799581321371813113387) (57663306356250000000) := rfl
  have hInt10 : (57663306356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57663306356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (799581321371813113387 : Int) * 57663306356250000000 = (799581321371813113387 : Int) * 57663306356250000000 := rfl
  have hBridge13 : (q11EdgeS001G012082P07U / q11EdgeS001G012082Y) = q11EdgeS001G012082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G012082P07LogK : Int := 1
def q11EdgeS001G012082P07LogDown : Rat := ((225381981095 : Rat) / 274877906944)
def q11EdgeS001G012082P07LogUp : Rat := ((901527924381 : Rat) / 1099511627776)
def q11EdgeS001G012082P07LogY : Rat := ((-49495925849 : Rat) / 500259888039)
theorem q11EdgeS001G012082P07LogK_exact : logRed q11EdgeS001G012082P07LogArgument = q11EdgeS001G012082P07LogK := by
  have hBridge1 : q11EdgeS001G012082P07LogArgument = N3.frac (642655346386629423524359542240534118611769) (391894142652336502610472147344253844140625) := rfl
  have hInt2 : (391894142652336502610472147344253844140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-102168148279022082888867312420016610722046 : Int) * 642655346386629423524359542240534118611769 + (167542454902633871016878747742290245537503 : Int) * 391894142652336502610472147344253844140625 = 1 := rfl
  have hBridge4 : q11EdgeS001G012082P07LogArgument.num = (642655346386629423524359542240534118611769 : Int) ∧ q11EdgeS001G012082P07LogArgument.den = (391894142652336502610472147344253844140625 : Nat) := N3.canonical hInt2 (-102168148279022082888867312420016610722046) (167542454902633871016878747742290245537503) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 642655346386629423524359542240534118611769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (642655346386629423524359542240534118611769 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 642655346386629423524359542240534118611769 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391894142652336502610472147344253844140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391894142652336502610472147344253844140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391894142652336502610472147344253844140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (391894142652336502610472147344253844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391894142652336502610472147344253844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (642655346386629423524359542240534118611769 : Int) * 1 * (391894142652336502610472147344253844140625 : Int) = (642655346386629423524359542240534118611769 : Int) * 391894142652336502610472147344253844140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G012082P07LogArgument / pow2z (0 : Int)) = N3.frac (642655346386629423524359542240534118611769) (391894142652336502610472147344253844140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (391894142652336502610472147344253844140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391894142652336502610472147344253844140624 rfl
  have hInt41 : (4 : Int) * 391894142652336502610472147344253844140625 < (642655346386629423524359542240534118611769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360389468550542260131190037344586979272806 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G012082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G012082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G012082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 642655346386629423524359542240534118611769 : Int) - (Nat.log2 391894142652336502610472147344253844140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G012082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G012082P07LogDown_exact : rdn (q11EdgeS001G012082P07LogArgument / pow2z q11EdgeS001G012082P07LogK) = q11EdgeS001G012082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G012082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G012082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P07LogArgument = N3.frac (642655346386629423524359542240534118611769) (391894142652336502610472147344253844140625) := rfl
  have hInt10 : (391894142652336502610472147344253844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783788285304673005220944294688507688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642655346386629423524359542240534118611769 : Int) * 1 * (783788285304673005220944294688507688281250 : Int) = (642655346386629423524359542240534118611769 : Int) * 391894142652336502610472147344253844140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P07LogArgument / pow2z q11EdgeS001G012082P07LogK) = N3.frac (642655346386629423524359542240534118611769) (783788285304673005220944294688507688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783788285304673005220944294688507688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901527924380 : Int) * 783788285304673005220944294688507688281250 ≤ (642655346386629423524359542240534118611769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430926989910253782634504026624228409020744 rfl
  have hInt18 : (642655346386629423524359542240534118611769 : Int) * 1099511627776 < ((901527924380 : Int)+1) * 783788285304673005220944294688507688281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 352861295394419222586440268064279279260505 rfl
  have hBridge19 : (rdn (q11EdgeS001G012082P07LogArgument / pow2z q11EdgeS001G012082P07LogK)) = N3.frac (901527924380) 1099511627776 := root129_rdn_cert (901527924380 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082P07LogDown = N3.frac (225381981095) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901527924380 : Int) * 274877906944 = (225381981095 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G012082P07LogArgument / pow2z q11EdgeS001G012082P07LogK)) = q11EdgeS001G012082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082P07LogUp_exact : rup (q11EdgeS001G012082P07LogArgument / pow2z q11EdgeS001G012082P07LogK) = q11EdgeS001G012082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G012082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G012082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P07LogArgument = N3.frac (642655346386629423524359542240534118611769) (391894142652336502610472147344253844140625) := rfl
  have hInt10 : (391894142652336502610472147344253844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783788285304673005220944294688507688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642655346386629423524359542240534118611769 : Int) * 1 * (783788285304673005220944294688507688281250 : Int) = (642655346386629423524359542240534118611769 : Int) * 391894142652336502610472147344253844140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P07LogArgument / pow2z q11EdgeS001G012082P07LogK) = N3.frac (642655346386629423524359542240534118611769) (783788285304673005220944294688507688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783788285304673005220944294688507688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901527924381 : Int)-1) * 783788285304673005220944294688507688281250 < (642655346386629423524359542240534118611769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 430926989910253782634504026624228409020743 rfl
  have hInt18 : (642655346386629423524359542240534118611769 : Int) * 1099511627776 ≤ (901527924381 : Int) * 783788285304673005220944294688507688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 352861295394419222586440268064279279260506 rfl
  have hBridge19 : (rup (q11EdgeS001G012082P07LogArgument / pow2z q11EdgeS001G012082P07LogK)) = N3.frac (901527924381) 1099511627776 := root129_rup_cert (901527924381 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082P07LogUp = N3.frac (901527924381) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901527924381 : Int) * 1099511627776 = (901527924381 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G012082P07LogArgument / pow2z q11EdgeS001G012082P07LogK)) = q11EdgeS001G012082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082P07LogY_exact : logCoordinate q11EdgeS001G012082P07LogDown = q11EdgeS001G012082P07LogY := by
  have hBridge1 : q11EdgeS001G012082P07LogDown = N3.frac (225381981095) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((225381981095 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-49495925849 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G012082P07LogDown - (1 : Rat)) = N3.frac (-49495925849) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((225381981095 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (500259888039 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G012082P07LogDown + (1 : Rat)) = N3.frac (500259888039) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-49495925849 : Int) * 274877906944 * (500259888039 : Int) = (-49495925849 : Int) * 274877906944 * (500259888039 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G012082P07LogDown - (1 : Rat)) / (q11EdgeS001G012082P07LogDown + (1 : Rat))) = N3.frac (-49495925849) (500259888039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G012082P07LogDown = ((q11EdgeS001G012082P07LogDown - (1 : Rat)) / (q11EdgeS001G012082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G012082P07LogDown = N3.frac (-49495925849) (500259888039) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G012082P07LogY = N3.frac (-49495925849) (500259888039) := rfl
  have hInt23 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-49495925849 : Int) * 500259888039 = (-49495925849 : Int) * 500259888039 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G012082P07LogDown = q11EdgeS001G012082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G012082P07LogH0 : Rat := ((126391966582809917998977086527178505364620283784487794640675074710491413153797218017685558752215141256988319036921224644 : Rat) / 125978458671923253911887641346863862927696777217936180482461798395984599440992575088836134116638973531063558757905988795)
def q11EdgeS001G012082P07LogH1 : Rat := ((168789302202759526624357850159827722152877318082886817960496988696019545670817521034077331786649 : Rat) / 503390398114463528187547842795047385410493849965735628774866564158387851169129492429650099148395)
def q11EdgeS001G012082P07LogH2 : Rat := ((405128549936076834395522207199731629817648066005987407282101602964669984 : Rat) / 2011470021027599848536420469734108165194707110226830053553900871650355995)
def q11EdgeS001G012082P07LogH3 : Rat := ((231405969910760641685960591078551455126543504157 : Rat) / 1607504497760710086041747609703763147099105970319)
def q11EdgeS001G012082P07LogH4 : Rat := ((102774375239613641676220 : Rat) / 917619837129573655973577)
def q11EdgeS001G012082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082P07LogP1 : Rat := ((2449846675649706370801 : Rat) / 250259955580792815265521)
def q11EdgeS001G012082P07LogP2 : Rat := ((6001748734191917609888412241609406505381601 : Rat) / 62630045367300392962665491287159603133731401441)
def q11EdgeS001G012082P07LogP3 : Rat := ((14703364184544902557010400260883503604012713480021675061309032401 : Rat) / 15673792371643635183400678984941102585932782677092182235484941857015761)
def q11EdgeS001G012082P07LogP4 : Rat := ((36020987868374285300397000473683996020552067505171483472647487697957097288574629323201 : Rat) / 3922522582710105414448424749052317288912939090642095808635323876558866372746463577373896876481)
def q11EdgeS001G012082P07LogP5 : Rat := ((88245897382955145799307273776861259913926221202948114077525028010114750868516070877961770026495756578254001 : Rat) / 981650327313687692819903698806731399436598264035866341421780247241438437202539546146775071038745248294001756555111601)
def q11EdgeS001G012082P07LogP6 : Rat := ((216188918343357787337330393419393998681848784676926324286984737779077612692384983930778812218989918530781681273380803946867824801 : Rat) / 245667767309394210095999762470090980864197427349227476693538441757705376376981400324269996113141588607376396827229089163097564786216602409121)
theorem q11EdgeS001G012082P07LogH6_exact : hsum (q11EdgeS001G012082P07LogY ^ 2) 6 0 = q11EdgeS001G012082P07LogH6 := by
  have hBridge1 : q11EdgeS001G012082P07LogY = N3.frac (-49495925849) (500259888039) := rfl
  have hInt2 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49495925849 : Int) * (-49495925849 : Int) * (250259955580792815265521 : Int) = (2449846675649706370801 : Int) * 500259888039 * 500259888039 := rfl
  have hBridge6 : (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) = N3.frac (2449846675649706370801) (250259955580792815265521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P07LogY ^ 2) = (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) := pow_two q11EdgeS001G012082P07LogY
  have hBridge8 : (q11EdgeS001G012082P07LogY ^ 2) = N3.frac (2449846675649706370801) (250259955580792815265521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G012082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G012082P07LogH5_exact : hsum (q11EdgeS001G012082P07LogY ^ 2) 5 1 = q11EdgeS001G012082P07LogH5 := by
  have hBridge1 : q11EdgeS001G012082P07LogY = N3.frac (-49495925849) (500259888039) := rfl
  have hInt2 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49495925849 : Int) * (-49495925849 : Int) * (250259955580792815265521 : Int) = (2449846675649706370801 : Int) * 500259888039 * 500259888039 := rfl
  have hBridge6 : (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) = N3.frac (2449846675649706370801) (250259955580792815265521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P07LogY ^ 2) = (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) := pow_two q11EdgeS001G012082P07LogY
  have hBridge8 : (q11EdgeS001G012082P07LogY ^ 2) = N3.frac (2449846675649706370801) (250259955580792815265521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2449846675649706370801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 250259955580792815265521 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G012082P07LogY ^ 2) * q11EdgeS001G012082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082P07LogY ^ 2) * q11EdgeS001G012082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082P07LogY ^ 2) * q11EdgeS001G012082P07LogH6)) = q11EdgeS001G012082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P07LogY ^ 2) 5 0 q11EdgeS001G012082P07LogH6 q11EdgeS001G012082P07LogH5 q11EdgeS001G012082P07LogH6_exact hBridge32
theorem q11EdgeS001G012082P07LogH4_exact : hsum (q11EdgeS001G012082P07LogY ^ 2) 4 2 = q11EdgeS001G012082P07LogH4 := by
  have hBridge1 : q11EdgeS001G012082P07LogY = N3.frac (-49495925849) (500259888039) := rfl
  have hInt2 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49495925849 : Int) * (-49495925849 : Int) * (250259955580792815265521 : Int) = (2449846675649706370801 : Int) * 500259888039 * 500259888039 := rfl
  have hBridge6 : (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) = N3.frac (2449846675649706370801) (250259955580792815265521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P07LogY ^ 2) = (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) := pow_two q11EdgeS001G012082P07LogY
  have hBridge8 : (q11EdgeS001G012082P07LogY ^ 2) = N3.frac (2449846675649706370801) (250259955580792815265521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P07LogH4 = N3.frac (102774375239613641676220) (917619837129573655973577) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2752859511388720967920731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2449846675649706370801 : Int) * (1 : Int) * (2752859511388720967920731 : Int) = (2449846675649706370801 : Int) * 250259955580792815265521 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G012082P07LogY ^ 2) * q11EdgeS001G012082P07LogH5) = N3.frac (2449846675649706370801) (2752859511388720967920731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2752859511388720967920731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (917619837129573655973577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2752859511388720967920731 + (2449846675649706370801 : Int) * 9) * (917619837129573655973577 : Int) = (102774375239613641676220 : Int) * 9 * 2752859511388720967920731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082P07LogY ^ 2) * q11EdgeS001G012082P07LogH5)) = N3.frac (102774375239613641676220) (917619837129573655973577) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (917619837129573655973577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (917619837129573655973577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102774375239613641676220 : Int) * 917619837129573655973577 = (102774375239613641676220 : Int) * 917619837129573655973577 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082P07LogY ^ 2) * q11EdgeS001G012082P07LogH5)) = q11EdgeS001G012082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P07LogY ^ 2) 4 1 q11EdgeS001G012082P07LogH5 q11EdgeS001G012082P07LogH4 q11EdgeS001G012082P07LogH5_exact hBridge32
theorem q11EdgeS001G012082P07LogH3_exact : hsum (q11EdgeS001G012082P07LogY ^ 2) 3 3 = q11EdgeS001G012082P07LogH3 := by
  have hBridge1 : q11EdgeS001G012082P07LogY = N3.frac (-49495925849) (500259888039) := rfl
  have hInt2 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49495925849 : Int) * (-49495925849 : Int) * (250259955580792815265521 : Int) = (2449846675649706370801 : Int) * 500259888039 * 500259888039 := rfl
  have hBridge6 : (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) = N3.frac (2449846675649706370801) (250259955580792815265521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P07LogY ^ 2) = (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) := pow_two q11EdgeS001G012082P07LogY
  have hBridge8 : (q11EdgeS001G012082P07LogY ^ 2) = N3.frac (2449846675649706370801) (250259955580792815265521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P07LogH3 = N3.frac (231405969910760641685960591078551455126543504157) (1607504497760710086041747609703763147099105970319) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P07LogH4 = N3.frac (102774375239613641676220) (917619837129573655973577) := rfl
  have hInt19 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (917619837129573655973577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (229643499680101440863106801386251878157015138617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2449846675649706370801 : Int) * (102774375239613641676220 : Int) * (229643499680101440863106801386251878157015138617 : Int) = (251781461522742974693398527471368138504052220 : Int) * 250259955580792815265521 * 917619837129573655973577 := rfl
  have hBridge23 : ((q11EdgeS001G012082P07LogY ^ 2) * q11EdgeS001G012082P07LogH4) = N3.frac (251781461522742974693398527471368138504052220) (229643499680101440863106801386251878157015138617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (229643499680101440863106801386251878157015138617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1607504497760710086041747609703763147099105970319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 229643499680101440863106801386251878157015138617 + (251781461522742974693398527471368138504052220 : Int) * 7) * (1607504497760710086041747609703763147099105970319 : Int) = (231405969910760641685960591078551455126543504157 : Int) * 7 * 229643499680101440863106801386251878157015138617 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082P07LogY ^ 2) * q11EdgeS001G012082P07LogH4)) = N3.frac (231405969910760641685960591078551455126543504157) (1607504497760710086041747609703763147099105970319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1607504497760710086041747609703763147099105970319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1607504497760710086041747609703763147099105970319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231405969910760641685960591078551455126543504157 : Int) * 1607504497760710086041747609703763147099105970319 = (231405969910760641685960591078551455126543504157 : Int) * 1607504497760710086041747609703763147099105970319 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082P07LogY ^ 2) * q11EdgeS001G012082P07LogH4)) = q11EdgeS001G012082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P07LogY ^ 2) 3 2 q11EdgeS001G012082P07LogH4 q11EdgeS001G012082P07LogH3 q11EdgeS001G012082P07LogH4_exact hBridge32
theorem q11EdgeS001G012082P07LogH2_exact : hsum (q11EdgeS001G012082P07LogY ^ 2) 2 4 = q11EdgeS001G012082P07LogH2 := by
  have hBridge1 : q11EdgeS001G012082P07LogY = N3.frac (-49495925849) (500259888039) := rfl
  have hInt2 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49495925849 : Int) * (-49495925849 : Int) * (250259955580792815265521 : Int) = (2449846675649706370801 : Int) * 500259888039 * 500259888039 := rfl
  have hBridge6 : (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) = N3.frac (2449846675649706370801) (250259955580792815265521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P07LogY ^ 2) = (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) := pow_two q11EdgeS001G012082P07LogY
  have hBridge8 : (q11EdgeS001G012082P07LogY ^ 2) = N3.frac (2449846675649706370801) (250259955580792815265521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P07LogH2 = N3.frac (405128549936076834395522207199731629817648066005987407282101602964669984) (2011470021027599848536420469734108165194707110226830053553900871650355995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P07LogH3 = N3.frac (231405969910760641685960591078551455126543504157) (1607504497760710086041747609703763147099105970319) := rfl
  have hInt19 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1607504497760710086041747609703763147099105970319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (402294004205519969707284093946821633038941422045366010710780174330071199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2449846675649706370801 : Int) * (231405969910760641685960591078551455126543504157 : Int) * (402294004205519969707284093946821633038941422045366010710780174330071199 : Int) = (566909146111372937647622650581999355741328792124279314264285726919757 : Int) * 250259955580792815265521 * 1607504497760710086041747609703763147099105970319 := rfl
  have hBridge23 : ((q11EdgeS001G012082P07LogY ^ 2) * q11EdgeS001G012082P07LogH3) = N3.frac (566909146111372937647622650581999355741328792124279314264285726919757) (402294004205519969707284093946821633038941422045366010710780174330071199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (402294004205519969707284093946821633038941422045366010710780174330071199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2011470021027599848536420469734108165194707110226830053553900871650355995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 402294004205519969707284093946821633038941422045366010710780174330071199 + (566909146111372937647622650581999355741328792124279314264285726919757 : Int) * 5) * (2011470021027599848536420469734108165194707110226830053553900871650355995 : Int) = (405128549936076834395522207199731629817648066005987407282101602964669984 : Int) * 5 * 402294004205519969707284093946821633038941422045366010710780174330071199 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082P07LogY ^ 2) * q11EdgeS001G012082P07LogH3)) = N3.frac (405128549936076834395522207199731629817648066005987407282101602964669984) (2011470021027599848536420469734108165194707110226830053553900871650355995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2011470021027599848536420469734108165194707110226830053553900871650355995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2011470021027599848536420469734108165194707110226830053553900871650355995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (405128549936076834395522207199731629817648066005987407282101602964669984 : Int) * 2011470021027599848536420469734108165194707110226830053553900871650355995 = (405128549936076834395522207199731629817648066005987407282101602964669984 : Int) * 2011470021027599848536420469734108165194707110226830053553900871650355995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082P07LogY ^ 2) * q11EdgeS001G012082P07LogH3)) = q11EdgeS001G012082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P07LogY ^ 2) 2 3 q11EdgeS001G012082P07LogH3 q11EdgeS001G012082P07LogH2 q11EdgeS001G012082P07LogH3_exact hBridge32
theorem q11EdgeS001G012082P07LogH1_exact : hsum (q11EdgeS001G012082P07LogY ^ 2) 1 5 = q11EdgeS001G012082P07LogH1 := by
  have hBridge1 : q11EdgeS001G012082P07LogY = N3.frac (-49495925849) (500259888039) := rfl
  have hInt2 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49495925849 : Int) * (-49495925849 : Int) * (250259955580792815265521 : Int) = (2449846675649706370801 : Int) * 500259888039 * 500259888039 := rfl
  have hBridge6 : (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) = N3.frac (2449846675649706370801) (250259955580792815265521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P07LogY ^ 2) = (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) := pow_two q11EdgeS001G012082P07LogY
  have hBridge8 : (q11EdgeS001G012082P07LogY ^ 2) = N3.frac (2449846675649706370801) (250259955580792815265521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P07LogH1 = N3.frac (168789302202759526624357850159827722152877318082886817960496988696019545670817521034077331786649) (503390398114463528187547842795047385410493849965735628774866564158387851169129492429650099148395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P07LogH2 = N3.frac (405128549936076834395522207199731629817648066005987407282101602964669984) (2011470021027599848536420469734108165194707110226830053553900871650355995) := rfl
  have hInt19 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2011470021027599848536420469734108165194707110226830053553900871650355995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (503390398114463528187547842795047385410493849965735628774866564158387851169129492429650099148395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2449846675649706370801 : Int) * (405128549936076834395522207199731629817648066005987407282101602964669984 : Int) * (503390398114463528187547842795047385410493849965735628774866564158387851169129492429650099148395 : Int) = (992502831271683895175235894811927016046034760974941702208133976556928614441023557527298737184 : Int) * 250259955580792815265521 * 2011470021027599848536420469734108165194707110226830053553900871650355995 := rfl
  have hBridge23 : ((q11EdgeS001G012082P07LogY ^ 2) * q11EdgeS001G012082P07LogH2) = N3.frac (992502831271683895175235894811927016046034760974941702208133976556928614441023557527298737184) (503390398114463528187547842795047385410493849965735628774866564158387851169129492429650099148395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (503390398114463528187547842795047385410493849965735628774866564158387851169129492429650099148395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (503390398114463528187547842795047385410493849965735628774866564158387851169129492429650099148395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 503390398114463528187547842795047385410493849965735628774866564158387851169129492429650099148395 + (992502831271683895175235894811927016046034760974941702208133976556928614441023557527298737184 : Int) * 3) * (503390398114463528187547842795047385410493849965735628774866564158387851169129492429650099148395 : Int) = (168789302202759526624357850159827722152877318082886817960496988696019545670817521034077331786649 : Int) * 3 * 503390398114463528187547842795047385410493849965735628774866564158387851169129492429650099148395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082P07LogY ^ 2) * q11EdgeS001G012082P07LogH2)) = N3.frac (168789302202759526624357850159827722152877318082886817960496988696019545670817521034077331786649) (503390398114463528187547842795047385410493849965735628774866564158387851169129492429650099148395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (503390398114463528187547842795047385410493849965735628774866564158387851169129492429650099148395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (503390398114463528187547842795047385410493849965735628774866564158387851169129492429650099148395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168789302202759526624357850159827722152877318082886817960496988696019545670817521034077331786649 : Int) * 503390398114463528187547842795047385410493849965735628774866564158387851169129492429650099148395 = (168789302202759526624357850159827722152877318082886817960496988696019545670817521034077331786649 : Int) * 503390398114463528187547842795047385410493849965735628774866564158387851169129492429650099148395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082P07LogY ^ 2) * q11EdgeS001G012082P07LogH2)) = q11EdgeS001G012082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P07LogY ^ 2) 1 4 q11EdgeS001G012082P07LogH2 q11EdgeS001G012082P07LogH1 q11EdgeS001G012082P07LogH2_exact hBridge32
theorem q11EdgeS001G012082P07LogH0_exact : hsum (q11EdgeS001G012082P07LogY ^ 2) 0 6 = q11EdgeS001G012082P07LogH0 := by
  have hBridge1 : q11EdgeS001G012082P07LogY = N3.frac (-49495925849) (500259888039) := rfl
  have hInt2 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49495925849 : Int) * (-49495925849 : Int) * (250259955580792815265521 : Int) = (2449846675649706370801 : Int) * 500259888039 * 500259888039 := rfl
  have hBridge6 : (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) = N3.frac (2449846675649706370801) (250259955580792815265521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P07LogY ^ 2) = (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) := pow_two q11EdgeS001G012082P07LogY
  have hBridge8 : (q11EdgeS001G012082P07LogY ^ 2) = N3.frac (2449846675649706370801) (250259955580792815265521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P07LogH0 = N3.frac (126391966582809917998977086527178505364620283784487794640675074710491413153797218017685558752215141256988319036921224644) (125978458671923253911887641346863862927696777217936180482461798395984599440992575088836134116638973531063558757905988795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P07LogH1 = N3.frac (168789302202759526624357850159827722152877318082886817960496988696019545670817521034077331786649) (503390398114463528187547842795047385410493849965735628774866564158387851169129492429650099148395) := rfl
  have hInt19 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (503390398114463528187547842795047385410493849965735628774866564158387851169129492429650099148395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125978458671923253911887641346863862927696777217936180482461798395984599440992575088836134116638973531063558757905988795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2449846675649706370801 : Int) * (168789302202759526624357850159827722152877318082886817960496988696019545670817521034077331786649 : Int) * (125978458671923253911887641346863862927696777217936180482461798395984599440992575088836134116638973531063558757905988795 : Int) = (413507910886664087089445180314642436923506566551614158213276314506813712804642928849424635576167725924760279015235849 : Int) * 250259955580792815265521 * 503390398114463528187547842795047385410493849965735628774866564158387851169129492429650099148395 := rfl
  have hBridge23 : ((q11EdgeS001G012082P07LogY ^ 2) * q11EdgeS001G012082P07LogH1) = N3.frac (413507910886664087089445180314642436923506566551614158213276314506813712804642928849424635576167725924760279015235849) (125978458671923253911887641346863862927696777217936180482461798395984599440992575088836134116638973531063558757905988795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125978458671923253911887641346863862927696777217936180482461798395984599440992575088836134116638973531063558757905988795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125978458671923253911887641346863862927696777217936180482461798395984599440992575088836134116638973531063558757905988795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125978458671923253911887641346863862927696777217936180482461798395984599440992575088836134116638973531063558757905988795 + (413507910886664087089445180314642436923506566551614158213276314506813712804642928849424635576167725924760279015235849 : Int) * 1) * (125978458671923253911887641346863862927696777217936180482461798395984599440992575088836134116638973531063558757905988795 : Int) = (126391966582809917998977086527178505364620283784487794640675074710491413153797218017685558752215141256988319036921224644 : Int) * 1 * 125978458671923253911887641346863862927696777217936180482461798395984599440992575088836134116638973531063558757905988795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082P07LogY ^ 2) * q11EdgeS001G012082P07LogH1)) = N3.frac (126391966582809917998977086527178505364620283784487794640675074710491413153797218017685558752215141256988319036921224644) (125978458671923253911887641346863862927696777217936180482461798395984599440992575088836134116638973531063558757905988795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125978458671923253911887641346863862927696777217936180482461798395984599440992575088836134116638973531063558757905988795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125978458671923253911887641346863862927696777217936180482461798395984599440992575088836134116638973531063558757905988795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126391966582809917998977086527178505364620283784487794640675074710491413153797218017685558752215141256988319036921224644 : Int) * 125978458671923253911887641346863862927696777217936180482461798395984599440992575088836134116638973531063558757905988795 = (126391966582809917998977086527178505364620283784487794640675074710491413153797218017685558752215141256988319036921224644 : Int) * 125978458671923253911887641346863862927696777217936180482461798395984599440992575088836134116638973531063558757905988795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082P07LogY ^ 2) * q11EdgeS001G012082P07LogH1)) = q11EdgeS001G012082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P07LogY ^ 2) 0 5 q11EdgeS001G012082P07LogH1 q11EdgeS001G012082P07LogH0 q11EdgeS001G012082P07LogH1_exact hBridge32
theorem q11EdgeS001G012082P07LogP0_exact : (q11EdgeS001G012082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G012082P07LogP0 := by
  have hBridge1 : q11EdgeS001G012082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G012082P07LogP1_exact : (q11EdgeS001G012082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G012082P07LogP1 := by
  have hBridge1 : q11EdgeS001G012082P07LogP1 = N3.frac (2449846675649706370801) (250259955580792815265521) := rfl
  have hBridge2 : q11EdgeS001G012082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082P07LogY = N3.frac (-49495925849) (500259888039) := rfl
  have hInt4 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49495925849 : Int) * (-49495925849 : Int) * (250259955580792815265521 : Int) = (2449846675649706370801 : Int) * 500259888039 * 500259888039 := rfl
  have hBridge8 : (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) = N3.frac (2449846675649706370801) (250259955580792815265521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P07LogY ^ 2) = (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) := pow_two q11EdgeS001G012082P07LogY
  have hBridge10 : (q11EdgeS001G012082P07LogY ^ 2) = N3.frac (2449846675649706370801) (250259955580792815265521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2449846675649706370801 : Int) * (250259955580792815265521 : Int) = (2449846675649706370801 : Int) * 1 * 250259955580792815265521 := rfl
  have hBridge15 : (q11EdgeS001G012082P07LogP0 * (q11EdgeS001G012082P07LogY ^ 2)) = N3.frac (2449846675649706370801) (250259955580792815265521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2449846675649706370801 : Int) * 250259955580792815265521 = (2449846675649706370801 : Int) * 250259955580792815265521 := rfl
  have hBridge19 : (q11EdgeS001G012082P07LogP0 * (q11EdgeS001G012082P07LogY ^ 2)) = q11EdgeS001G012082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P07LogY ^ 2) 0 q11EdgeS001G012082P07LogP0 q11EdgeS001G012082P07LogP1 q11EdgeS001G012082P07LogP0_exact hBridge19
theorem q11EdgeS001G012082P07LogP2_exact : (q11EdgeS001G012082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G012082P07LogP2 := by
  have hBridge1 : q11EdgeS001G012082P07LogP2 = N3.frac (6001748734191917609888412241609406505381601) (62630045367300392962665491287159603133731401441) := rfl
  have hBridge2 : q11EdgeS001G012082P07LogP1 = N3.frac (2449846675649706370801) (250259955580792815265521) := rfl
  have hBridge3 : q11EdgeS001G012082P07LogY = N3.frac (-49495925849) (500259888039) := rfl
  have hInt4 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49495925849 : Int) * (-49495925849 : Int) * (250259955580792815265521 : Int) = (2449846675649706370801 : Int) * 500259888039 * 500259888039 := rfl
  have hBridge8 : (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) = N3.frac (2449846675649706370801) (250259955580792815265521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P07LogY ^ 2) = (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) := pow_two q11EdgeS001G012082P07LogY
  have hBridge10 : (q11EdgeS001G012082P07LogY ^ 2) = N3.frac (2449846675649706370801) (250259955580792815265521) := hBridge9.trans hBridge8
  have hInt11 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62630045367300392962665491287159603133731401441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2449846675649706370801 : Int) * (2449846675649706370801 : Int) * (62630045367300392962665491287159603133731401441 : Int) = (6001748734191917609888412241609406505381601 : Int) * 250259955580792815265521 * 250259955580792815265521 := rfl
  have hBridge15 : (q11EdgeS001G012082P07LogP1 * (q11EdgeS001G012082P07LogY ^ 2)) = N3.frac (6001748734191917609888412241609406505381601) (62630045367300392962665491287159603133731401441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62630045367300392962665491287159603133731401441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62630045367300392962665491287159603133731401441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6001748734191917609888412241609406505381601 : Int) * 62630045367300392962665491287159603133731401441 = (6001748734191917609888412241609406505381601 : Int) * 62630045367300392962665491287159603133731401441 := rfl
  have hBridge19 : (q11EdgeS001G012082P07LogP1 * (q11EdgeS001G012082P07LogY ^ 2)) = q11EdgeS001G012082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P07LogY ^ 2) 1 q11EdgeS001G012082P07LogP1 q11EdgeS001G012082P07LogP2 q11EdgeS001G012082P07LogP1_exact hBridge19
theorem q11EdgeS001G012082P07LogP3_exact : (q11EdgeS001G012082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G012082P07LogP3 := by
  have hBridge1 : q11EdgeS001G012082P07LogP3 = N3.frac (14703364184544902557010400260883503604012713480021675061309032401) (15673792371643635183400678984941102585932782677092182235484941857015761) := rfl
  have hBridge2 : q11EdgeS001G012082P07LogP2 = N3.frac (6001748734191917609888412241609406505381601) (62630045367300392962665491287159603133731401441) := rfl
  have hBridge3 : q11EdgeS001G012082P07LogY = N3.frac (-49495925849) (500259888039) := rfl
  have hInt4 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49495925849 : Int) * (-49495925849 : Int) * (250259955580792815265521 : Int) = (2449846675649706370801 : Int) * 500259888039 * 500259888039 := rfl
  have hBridge8 : (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) = N3.frac (2449846675649706370801) (250259955580792815265521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P07LogY ^ 2) = (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) := pow_two q11EdgeS001G012082P07LogY
  have hBridge10 : (q11EdgeS001G012082P07LogY ^ 2) = N3.frac (2449846675649706370801) (250259955580792815265521) := hBridge9.trans hBridge8
  have hInt11 : (62630045367300392962665491287159603133731401441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15673792371643635183400678984941102585932782677092182235484941857015761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6001748734191917609888412241609406505381601 : Int) * (2449846675649706370801 : Int) * (15673792371643635183400678984941102585932782677092182235484941857015761 : Int) = (14703364184544902557010400260883503604012713480021675061309032401 : Int) * 62630045367300392962665491287159603133731401441 * 250259955580792815265521 := rfl
  have hBridge15 : (q11EdgeS001G012082P07LogP2 * (q11EdgeS001G012082P07LogY ^ 2)) = N3.frac (14703364184544902557010400260883503604012713480021675061309032401) (15673792371643635183400678984941102585932782677092182235484941857015761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15673792371643635183400678984941102585932782677092182235484941857015761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15673792371643635183400678984941102585932782677092182235484941857015761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14703364184544902557010400260883503604012713480021675061309032401 : Int) * 15673792371643635183400678984941102585932782677092182235484941857015761 = (14703364184544902557010400260883503604012713480021675061309032401 : Int) * 15673792371643635183400678984941102585932782677092182235484941857015761 := rfl
  have hBridge19 : (q11EdgeS001G012082P07LogP2 * (q11EdgeS001G012082P07LogY ^ 2)) = q11EdgeS001G012082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P07LogY ^ 2) 2 q11EdgeS001G012082P07LogP2 q11EdgeS001G012082P07LogP3 q11EdgeS001G012082P07LogP2_exact hBridge19
theorem q11EdgeS001G012082P07LogP4_exact : (q11EdgeS001G012082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G012082P07LogP4 := by
  have hBridge1 : q11EdgeS001G012082P07LogP4 = N3.frac (36020987868374285300397000473683996020552067505171483472647487697957097288574629323201) (3922522582710105414448424749052317288912939090642095808635323876558866372746463577373896876481) := rfl
  have hBridge2 : q11EdgeS001G012082P07LogP3 = N3.frac (14703364184544902557010400260883503604012713480021675061309032401) (15673792371643635183400678984941102585932782677092182235484941857015761) := rfl
  have hBridge3 : q11EdgeS001G012082P07LogY = N3.frac (-49495925849) (500259888039) := rfl
  have hInt4 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49495925849 : Int) * (-49495925849 : Int) * (250259955580792815265521 : Int) = (2449846675649706370801 : Int) * 500259888039 * 500259888039 := rfl
  have hBridge8 : (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) = N3.frac (2449846675649706370801) (250259955580792815265521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P07LogY ^ 2) = (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) := pow_two q11EdgeS001G012082P07LogY
  have hBridge10 : (q11EdgeS001G012082P07LogY ^ 2) = N3.frac (2449846675649706370801) (250259955580792815265521) := hBridge9.trans hBridge8
  have hInt11 : (15673792371643635183400678984941102585932782677092182235484941857015761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3922522582710105414448424749052317288912939090642095808635323876558866372746463577373896876481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14703364184544902557010400260883503604012713480021675061309032401 : Int) * (2449846675649706370801 : Int) * (3922522582710105414448424749052317288912939090642095808635323876558866372746463577373896876481 : Int) = (36020987868374285300397000473683996020552067505171483472647487697957097288574629323201 : Int) * 15673792371643635183400678984941102585932782677092182235484941857015761 * 250259955580792815265521 := rfl
  have hBridge15 : (q11EdgeS001G012082P07LogP3 * (q11EdgeS001G012082P07LogY ^ 2)) = N3.frac (36020987868374285300397000473683996020552067505171483472647487697957097288574629323201) (3922522582710105414448424749052317288912939090642095808635323876558866372746463577373896876481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3922522582710105414448424749052317288912939090642095808635323876558866372746463577373896876481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3922522582710105414448424749052317288912939090642095808635323876558866372746463577373896876481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36020987868374285300397000473683996020552067505171483472647487697957097288574629323201 : Int) * 3922522582710105414448424749052317288912939090642095808635323876558866372746463577373896876481 = (36020987868374285300397000473683996020552067505171483472647487697957097288574629323201 : Int) * 3922522582710105414448424749052317288912939090642095808635323876558866372746463577373896876481 := rfl
  have hBridge19 : (q11EdgeS001G012082P07LogP3 * (q11EdgeS001G012082P07LogY ^ 2)) = q11EdgeS001G012082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P07LogY ^ 2) 3 q11EdgeS001G012082P07LogP3 q11EdgeS001G012082P07LogP4 q11EdgeS001G012082P07LogP3_exact hBridge19
theorem q11EdgeS001G012082P07LogP5_exact : (q11EdgeS001G012082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G012082P07LogP5 := by
  have hBridge1 : q11EdgeS001G012082P07LogP5 = N3.frac (88245897382955145799307273776861259913926221202948114077525028010114750868516070877961770026495756578254001) (981650327313687692819903698806731399436598264035866341421780247241438437202539546146775071038745248294001756555111601) := rfl
  have hBridge2 : q11EdgeS001G012082P07LogP4 = N3.frac (36020987868374285300397000473683996020552067505171483472647487697957097288574629323201) (3922522582710105414448424749052317288912939090642095808635323876558866372746463577373896876481) := rfl
  have hBridge3 : q11EdgeS001G012082P07LogY = N3.frac (-49495925849) (500259888039) := rfl
  have hInt4 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49495925849 : Int) * (-49495925849 : Int) * (250259955580792815265521 : Int) = (2449846675649706370801 : Int) * 500259888039 * 500259888039 := rfl
  have hBridge8 : (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) = N3.frac (2449846675649706370801) (250259955580792815265521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P07LogY ^ 2) = (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) := pow_two q11EdgeS001G012082P07LogY
  have hBridge10 : (q11EdgeS001G012082P07LogY ^ 2) = N3.frac (2449846675649706370801) (250259955580792815265521) := hBridge9.trans hBridge8
  have hInt11 : (3922522582710105414448424749052317288912939090642095808635323876558866372746463577373896876481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (981650327313687692819903698806731399436598264035866341421780247241438437202539546146775071038745248294001756555111601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36020987868374285300397000473683996020552067505171483472647487697957097288574629323201 : Int) * (2449846675649706370801 : Int) * (981650327313687692819903698806731399436598264035866341421780247241438437202539546146775071038745248294001756555111601 : Int) = (88245897382955145799307273776861259913926221202948114077525028010114750868516070877961770026495756578254001 : Int) * 3922522582710105414448424749052317288912939090642095808635323876558866372746463577373896876481 * 250259955580792815265521 := rfl
  have hBridge15 : (q11EdgeS001G012082P07LogP4 * (q11EdgeS001G012082P07LogY ^ 2)) = N3.frac (88245897382955145799307273776861259913926221202948114077525028010114750868516070877961770026495756578254001) (981650327313687692819903698806731399436598264035866341421780247241438437202539546146775071038745248294001756555111601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (981650327313687692819903698806731399436598264035866341421780247241438437202539546146775071038745248294001756555111601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (981650327313687692819903698806731399436598264035866341421780247241438437202539546146775071038745248294001756555111601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88245897382955145799307273776861259913926221202948114077525028010114750868516070877961770026495756578254001 : Int) * 981650327313687692819903698806731399436598264035866341421780247241438437202539546146775071038745248294001756555111601 = (88245897382955145799307273776861259913926221202948114077525028010114750868516070877961770026495756578254001 : Int) * 981650327313687692819903698806731399436598264035866341421780247241438437202539546146775071038745248294001756555111601 := rfl
  have hBridge19 : (q11EdgeS001G012082P07LogP4 * (q11EdgeS001G012082P07LogY ^ 2)) = q11EdgeS001G012082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P07LogY ^ 2) 4 q11EdgeS001G012082P07LogP4 q11EdgeS001G012082P07LogP5 q11EdgeS001G012082P07LogP4_exact hBridge19
theorem q11EdgeS001G012082P07LogP6_exact : (q11EdgeS001G012082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G012082P07LogP6 := by
  have hBridge1 : q11EdgeS001G012082P07LogP6 = N3.frac (216188918343357787337330393419393998681848784676926324286984737779077612692384983930778812218989918530781681273380803946867824801) (245667767309394210095999762470090980864197427349227476693538441757705376376981400324269996113141588607376396827229089163097564786216602409121) := rfl
  have hBridge2 : q11EdgeS001G012082P07LogP5 = N3.frac (88245897382955145799307273776861259913926221202948114077525028010114750868516070877961770026495756578254001) (981650327313687692819903698806731399436598264035866341421780247241438437202539546146775071038745248294001756555111601) := rfl
  have hBridge3 : q11EdgeS001G012082P07LogY = N3.frac (-49495925849) (500259888039) := rfl
  have hInt4 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49495925849 : Int) * (-49495925849 : Int) * (250259955580792815265521 : Int) = (2449846675649706370801 : Int) * 500259888039 * 500259888039 := rfl
  have hBridge8 : (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) = N3.frac (2449846675649706370801) (250259955580792815265521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P07LogY ^ 2) = (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) := pow_two q11EdgeS001G012082P07LogY
  have hBridge10 : (q11EdgeS001G012082P07LogY ^ 2) = N3.frac (2449846675649706370801) (250259955580792815265521) := hBridge9.trans hBridge8
  have hInt11 : (981650327313687692819903698806731399436598264035866341421780247241438437202539546146775071038745248294001756555111601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (245667767309394210095999762470090980864197427349227476693538441757705376376981400324269996113141588607376396827229089163097564786216602409121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88245897382955145799307273776861259913926221202948114077525028010114750868516070877961770026495756578254001 : Int) * (2449846675649706370801 : Int) * (245667767309394210095999762470090980864197427349227476693538441757705376376981400324269996113141588607376396827229089163097564786216602409121 : Int) = (216188918343357787337330393419393998681848784676926324286984737779077612692384983930778812218989918530781681273380803946867824801 : Int) * 981650327313687692819903698806731399436598264035866341421780247241438437202539546146775071038745248294001756555111601 * 250259955580792815265521 := rfl
  have hBridge15 : (q11EdgeS001G012082P07LogP5 * (q11EdgeS001G012082P07LogY ^ 2)) = N3.frac (216188918343357787337330393419393998681848784676926324286984737779077612692384983930778812218989918530781681273380803946867824801) (245667767309394210095999762470090980864197427349227476693538441757705376376981400324269996113141588607376396827229089163097564786216602409121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (245667767309394210095999762470090980864197427349227476693538441757705376376981400324269996113141588607376396827229089163097564786216602409121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (245667767309394210095999762470090980864197427349227476693538441757705376376981400324269996113141588607376396827229089163097564786216602409121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (216188918343357787337330393419393998681848784676926324286984737779077612692384983930778812218989918530781681273380803946867824801 : Int) * 245667767309394210095999762470090980864197427349227476693538441757705376376981400324269996113141588607376396827229089163097564786216602409121 = (216188918343357787337330393419393998681848784676926324286984737779077612692384983930778812218989918530781681273380803946867824801 : Int) * 245667767309394210095999762470090980864197427349227476693538441757705376376981400324269996113141588607376396827229089163097564786216602409121 := rfl
  have hBridge19 : (q11EdgeS001G012082P07LogP5 * (q11EdgeS001G012082P07LogY ^ 2)) = q11EdgeS001G012082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P07LogY ^ 2) 5 q11EdgeS001G012082P07LogP5 q11EdgeS001G012082P07LogP6 q11EdgeS001G012082P07LogP5_exact hBridge19
def q11EdgeS001G012082P07LogPositive : QI := ⟨((543836936895 : Rat) / 1099511627776), ((271918468449 : Rat) / 549755813888)⟩
theorem q11EdgeS001G012082P07LogPositive_exact : logPos q11EdgeS001G012082P07LogArgument q11EdgeS001G012082P07LogK = q11EdgeS001G012082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G012082P07LogArgument q11EdgeS001G012082P07LogK q11EdgeS001G012082P07LogDown q11EdgeS001G012082P07LogUp q11EdgeS001G012082P07LogY q11EdgeS001G012082P07LogH0 q11EdgeS001G012082P07LogP6 q11EdgeS001G012082P07LogPositive
    q11EdgeS001G012082P07LogDown_exact q11EdgeS001G012082P07LogUp_exact q11EdgeS001G012082P07LogY_exact q11EdgeS001G012082P07LogH0_exact q11EdgeS001G012082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P07LogDown = N3.frac (225381981095) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G012082P07LogUp = N3.frac (901527924381) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G012082P07LogY = N3.frac (-49495925849) (500259888039) := rfl
  have hBridge7 : q11EdgeS001G012082P07LogH0 = N3.frac (126391966582809917998977086527178505364620283784487794640675074710491413153797218017685558752215141256988319036921224644) (125978458671923253911887641346863862927696777217936180482461798395984599440992575088836134116638973531063558757905988795) := rfl
  have hBridge8 : q11EdgeS001G012082P07LogP6 = N3.frac (216188918343357787337330393419393998681848784676926324286984737779077612692384983930778812218989918530781681273380803946867824801) (245667767309394210095999762470090980864197427349227476693538441757705376376981400324269996113141588607376396827229089163097564786216602409121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (225381981095 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225381981094 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G012082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (500259888039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500259888038 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-49495925849 : Int) * 1 < (0 : Int) * 500259888039 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49495925848 rfl
  have hBridge16 : q11EdgeS001G012082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G012082P07LogY) = N3.frac (49495925849) (500259888039) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-49495925849) (500259888039))
  have hInt18 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (125978458671923253911887641346863862927696777217936180482461798395984599440992575088836134116638973531063558757905988795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63021969630542115634761480231329903231984632523185879550803636268669845503519207600971464932007401065633740392822947860674288523005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-49495925849 : Int) * (126391966582809917998977086527178505364620283784487794640675074710491413153797218017685558752215141256988319036921224644 : Int) * (63021969630542115634761480231329903231984632523185879550803636268669845503519207600971464932007401065633740392822947860674288523005 : Int) = (-6255887405892045619339140332599284224713894274238344979980393097173018127811570335785851186597773596150954492110608028233695422756 : Int) * 500259888039 * 125978458671923253911887641346863862927696777217936180482461798395984599440992575088836134116638973531063558757905988795 := rfl
  have hBridge22 : (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogH0) = N3.frac (-6255887405892045619339140332599284224713894274238344979980393097173018127811570335785851186597773596150954492110608028233695422756) (63021969630542115634761480231329903231984632523185879550803636268669845503519207600971464932007401065633740392822947860674288523005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (63021969630542115634761480231329903231984632523185879550803636268669845503519207600971464932007401065633740392822947860674288523005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63021969630542115634761480231329903231984632523185879550803636268669845503519207600971464932007401065633740392822947860674288523005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6255887405892045619339140332599284224713894274238344979980393097173018127811570335785851186597773596150954492110608028233695422756 : Int) * (63021969630542115634761480231329903231984632523185879550803636268669845503519207600971464932007401065633740392822947860674288523005 : Int) = (-12511774811784091238678280665198568449427788548476689959960786194346036255623140671571702373195547192301908984221216056467390845512 : Int) * 1 * 63021969630542115634761480231329903231984632523185879550803636268669845503519207600971464932007401065633740392822947860674288523005 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogH0)) = N3.frac (-12511774811784091238678280665198568449427788548476689959960786194346036255623140671571702373195547192301908984221216056467390845512) (63021969630542115634761480231329903231984632523185879550803636268669845503519207600971464932007401065633740392822947860674288523005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (245667767309394210095999762470090980864197427349227476693538441757705376376981400324269996113141588607376396827229089163097564786216602409121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122897729768988651815539684615058308173267096469316374043852022788452213951897070783004746549967176293280714206320858971335135970386266491589849132403719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49495925849 : Int) * (216188918343357787337330393419393998681848784676926324286984737779077612692384983930778812218989918530781681273380803946867824801 : Int) * (122897729768988651815539684615058308173267096469316374043852022788452213951897070783004746549967176293280714206320858971335135970386266491589849132403719 : Int) = (10700470671698352963725216302300322917272391188599912768144724376907934461438228411598884638411420157278121120314808169694176392154219181049 : Int) * 500259888039 * 245667767309394210095999762470090980864197427349227476693538441757705376376981400324269996113141588607376396827229089163097564786216602409121 := rfl
  have hBridge32 : ((-q11EdgeS001G012082P07LogY) * q11EdgeS001G012082P07LogP6) = N3.frac (10700470671698352963725216302300322917272391188599912768144724376907934461438228411598884638411420157278121120314808169694176392154219181049) (122897729768988651815539684615058308173267096469316374043852022788452213951897070783004746549967176293280714206320858971335135970386266491589849132403719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (500259888039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-49495925849 : Int) * (-49495925849 : Int) * (250259955580792815265521 : Int) = (2449846675649706370801 : Int) * 500259888039 * 500259888039 := rfl
  have hBridge37 : (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) = N3.frac (2449846675649706370801) (250259955580792815265521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G012082P07LogY ^ 2) = (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogY) := pow_two q11EdgeS001G012082P07LogY
  have hBridge39 : (q11EdgeS001G012082P07LogY ^ 2) = N3.frac (2449846675649706370801) (250259955580792815265521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 250259955580792815265521 - (2449846675649706370801 : Int) * 1) * (250259955580792815265521 : Int) = (247810108905143108894720 : Int) * 1 * 250259955580792815265521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G012082P07LogY ^ 2)) = N3.frac (247810108905143108894720) (250259955580792815265521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (122897729768988651815539684615058308173267096469316374043852022788452213951897070783004746549967176293280714206320858971335135970386266491589849132403719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (250259955580792815265521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (121694658370607246447191557730502096567906181952397233445885299324712016718369758256446578994297722551834200613288167151954196230973407276706295793582080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (247810108905143108894720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10700470671698352963725216302300322917272391188599912768144724376907934461438228411598884638411420157278121120314808169694176392154219181049 : Int) * 250259955580792815265521 * (121694658370607246447191557730502096567906181952397233445885299324712016718369758256446578994297722551834200613288167151954196230973407276706295793582080 : Int) = (10700470671698352963725216302300322917272391188599912768144724376907934461438228411598884638411420157278121120314808169694176392154219181049 : Int) * 122897729768988651815539684615058308173267096469316374043852022788452213951897070783004746549967176293280714206320858971335135970386266491589849132403719 * (247810108905143108894720 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G012082P07LogY) * q11EdgeS001G012082P07LogP6) / ((1 : Rat) - (q11EdgeS001G012082P07LogY ^ 2))) = N3.frac (10700470671698352963725216302300322917272391188599912768144724376907934461438228411598884638411420157278121120314808169694176392154219181049) (121694658370607246447191557730502096567906181952397233445885299324712016718369758256446578994297722551834200613288167151954196230973407276706295793582080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (121694658370607246447191557730502096567906181952397233445885299324712016718369758256446578994297722551834200613288167151954196230973407276706295793582080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (60847329185303623223595778865251048283953090976198616722942649662356008359184879128223289497148861275917100306644083575977098115486703638353147896791040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10700470671698352963725216302300322917272391188599912768144724376907934461438228411598884638411420157278121120314808169694176392154219181049 : Int) * (60847329185303623223595778865251048283953090976198616722942649662356008359184879128223289497148861275917100306644083575977098115486703638353147896791040 : Int) = (10700470671698352963725216302300322917272391188599912768144724376907934461438228411598884638411420157278121120314808169694176392154219181049 : Int) * 1 * 121694658370607246447191557730502096567906181952397233445885299324712016718369758256446578994297722551834200613288167151954196230973407276706295793582080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G012082P07LogY) * q11EdgeS001G012082P07LogP6) / ((1 : Rat) - (q11EdgeS001G012082P07LogY ^ 2)))) = N3.frac (10700470671698352963725216302300322917272391188599912768144724376907934461438228411598884638411420157278121120314808169694176392154219181049) (60847329185303623223595778865251048283953090976198616722942649662356008359184879128223289497148861275917100306644083575977098115486703638353147896791040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G012082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G012082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G012082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G012082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((901527924381 : Int) * 274877906944 - (225381981095 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G012082P07LogUp - q11EdgeS001G012082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901527924380 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (225381981095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (901527924380 : Int) = (1 : Int) * 1099511627776 * (225381981095 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G012082P07LogUp - q11EdgeS001G012082P07LogDown) / q11EdgeS001G012082P07LogDown) = N3.frac (1) (901527924380) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (63021969630542115634761480231329903231984632523185879550803636268669845503519207600971464932007401065633740392822947860674288523005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (60847329185303623223595778865251048283953090976198616722942649662356008359184879128223289497148861275917100306644083575977098115486703638353147896791040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (937048869453675797643374994524866143572877601033458697533316804800282528731447138574638658256092463649123344722318887070047310978495236030638477610582016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12511774811784091238678280665198568449427788548476689959960786194346036255623140671571702373195547192301908984221216056467390845512 : Int) * 60847329185303623223595778865251048283953090976198616722942649662356008359184879128223289497148861275917100306644083575977098115486703638353147896791040 - (10700470671698352963725216302300322917272391188599912768144724376907934461438228411598884638411420157278121120314808169694176392154219181049 : Int) * 63021969630542115634761480231329903231984632523185879550803636268669845503519207600971464932007401065633740392822947860674288523005) * (937048869453675797643374994524866143572877601033458697533316804800282528731447138574638658256092463649123344722318887070047310978495236030638477610582016 : Int) = (-186032656722455311656401416869408966852803251690812651976350171972039379691076222480030569377390575269667127394364487248372649515253937270198183090937953 : Int) * 63021969630542115634761480231329903231984632523185879550803636268669845503519207600971464932007401065633740392822947860674288523005 * 60847329185303623223595778865251048283953090976198616722942649662356008359184879128223289497148861275917100306644083575977098115486703638353147896791040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P07LogY) * q11EdgeS001G012082P07LogP6) / ((1 : Rat) - (q11EdgeS001G012082P07LogY ^ 2))))) = N3.frac (-186032656722455311656401416869408966852803251690812651976350171972039379691076222480030569377390575269667127394364487248372649515253937270198183090937953) (937048869453675797643374994524866143572877601033458697533316804800282528731447138574638658256092463649123344722318887070047310978495236030638477610582016) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G012082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (937048869453675797643374994524866143572877601033458697533316804800282528731447138574638658256092463649123344722318887070047310978495236030638477610582016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (446819720007741831609427926313813277994574356571893070952089693451062454572413987433738068702741844009935066567573016676925330628631227507895697408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-186032656722455311656401416869408966852803251690812651976350171972039379691076222480030569377390575269667127394364487248372649515253937270198183090937953 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 937048869453675797643374994524866143572877601033458697533316804800282528731447138574638658256092463649123344722318887070047310978495236030638477610582016) * (446819720007741831609427926313813277994574356571893070952089693451062454572413987433738068702741844009935066567573016676925330628631227507895697408000000000000000000000 : Int) = (221004545777437366132470674766274133287238519484575664551301019993719964615142502966689489659862019335819551780437912257340388165594958461072734468730172532481219188011 : Int) * 937048869453675797643374994524866143572877601033458697533316804800282528731447138574638658256092463649123344722318887070047310978495236030638477610582016 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P07LogY) * q11EdgeS001G012082P07LogP6) / ((1 : Rat) - (q11EdgeS001G012082P07LogY ^ 2))))) + ((q11EdgeS001G012082P07LogK : Rat) * L2.lo)) = N3.frac (221004545777437366132470674766274133287238519484575664551301019993719964615142502966689489659862019335819551780437912257340388165594958461072734468730172532481219188011) (446819720007741831609427926313813277994574356571893070952089693451062454572413987433738068702741844009935066567573016676925330628631227507895697408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (63021969630542115634761480231329903231984632523185879550803636268669845503519207600971464932007401065633740392822947860674288523005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (60847329185303623223595778865251048283953090976198616722942649662356008359184879128223289497148861275917100306644083575977098115486703638353147896791040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4685244347268378988216874972624330717864388005167293487666584024001412643657235692873193291280462318245616723611594435350236554892476180153192388052910080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12511774811784091238678280665198568449427788548476689959960786194346036255623140671571702373195547192301908984221216056467390845512 : Int) * 60847329185303623223595778865251048283953090976198616722942649662356008359184879128223289497148861275917100306644083575977098115486703638353147896791040 + (10700470671698352963725216302300322917272391188599912768144724376907934461438228411598884638411420157278121120314808169694176392154219181049 : Int) * 63021969630542115634761480231329903231984632523185879550803636268669845503519207600971464932007401065633740392822947860674288523005) * (4685244347268378988216874972624330717864388005167293487666584024001412643657235692873193291280462318245616723611594435350236554892476180153192388052910080 : Int) = (-930163283610628685798565537990631150953462008724803311638706473293902610901337290493091359711566648114020278267601605589334767118136783186599165700808219 : Int) * 63021969630542115634761480231329903231984632523185879550803636268669845503519207600971464932007401065633740392822947860674288523005 * 60847329185303623223595778865251048283953090976198616722942649662356008359184879128223289497148861275917100306644083575977098115486703638353147896791040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P07LogY) * q11EdgeS001G012082P07LogP6) / ((1 : Rat) - (q11EdgeS001G012082P07LogY ^ 2))))) = N3.frac (-930163283610628685798565537990631150953462008724803311638706473293902610901337290493091359711566648114020278267601605589334767118136783186599165700808219) (4685244347268378988216874972624330717864388005167293487666584024001412643657235692873193291280462318245616723611594435350236554892476180153192388052910080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4685244347268378988216874972624330717864388005167293487666584024001412643657235692873193291280462318245616723611594435350236554892476180153192388052910080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901527924380 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4685244347268378988216874972624330717864388005167293487666584024001412643657235692873193291280462318245616723611594435350236554892476180153192388052910080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-930163283610628685798565537990631150953462008724803311638706473293902610901337290493091359711566648114020278267601605589334767118136783186599165700808219 : Int) * 901527924380 + (1 : Int) * 4685244347268378988216874972624330717864388005167293487666584024001412643657235692873193291280462318245616723611594435350236554892476180153192388052910080) * (4685244347268378988216874972624330717864388005167293487666584024001412643657235692873193291280462318245616723611594435350236554892476180153192388052910080 : Int) = (-930163283605431681667506013074113694857063049704613512639762576057428432566134414540598796840129712567546371364430038270909255037882525899283173022834203 : Int) * 4685244347268378988216874972624330717864388005167293487666584024001412643657235692873193291280462318245616723611594435350236554892476180153192388052910080 * 901527924380 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P07LogY) * q11EdgeS001G012082P07LogP6) / ((1 : Rat) - (q11EdgeS001G012082P07LogY ^ 2))))) + ((q11EdgeS001G012082P07LogUp - q11EdgeS001G012082P07LogDown) / q11EdgeS001G012082P07LogDown)) = N3.frac (-930163283605431681667506013074113694857063049704613512639762576057428432566134414540598796840129712567546371364430038270909255037882525899283173022834203) (4685244347268378988216874972624330717864388005167293487666584024001412643657235692873193291280462318245616723611594435350236554892476180153192388052910080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G012082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4685244347268378988216874972624330717864388005167293487666584024001412643657235692873193291280462318245616723611594435350236554892476180153192388052910080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (446819720007741831609427926313813277994574356571893070952089693451062454572413987433738068702741844009935066567573016676925330628631227507895697408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-930163283605431681667506013074113694857063049704613512639762576057428432566134414540598796840129712567546371364430038270909255037882525899283173022834203 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4685244347268378988216874972624330717864388005167293487666584024001412643657235692873193291280462318245616723611594435350236554892476180153192388052910080) * (446819720007741831609427926313813277994574356571893070952089693451062454572413987433738068702741844009935066567573016676925330628631227507895697408000000000000000000000 : Int) = (221004545778090144435539438081493966508213449649110622242479596635559541276911729220538086489322201475565498559562444984505573069884085323318101422269833766397806291669 : Int) * 4685244347268378988216874972624330717864388005167293487666584024001412643657235692873193291280462318245616723611594435350236554892476180153192388052910080 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P07LogY) * q11EdgeS001G012082P07LogP6) / ((1 : Rat) - (q11EdgeS001G012082P07LogY ^ 2))))) + ((q11EdgeS001G012082P07LogUp - q11EdgeS001G012082P07LogDown) / q11EdgeS001G012082P07LogDown)) + ((q11EdgeS001G012082P07LogK : Rat) * L2.hi)) = N3.frac (221004545778090144435539438081493966508213449649110622242479596635559541276911729220538086489322201475565498559562444984505573069884085323318101422269833766397806291669) (446819720007741831609427926313813277994574356571893070952089693451062454572413987433738068702741844009935066567573016676925330628631227507895697408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (446819720007741831609427926313813277994574356571893070952089693451062454572413987433738068702741844009935066567573016676925330628631227507895697408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (543836936895 : Int) * 446819720007741831609427926313813277994574356571893070952089693451062454572413987433738068702741844009935066567573016676925330628631227507895697408000000000000000000000 ≤ (221004545777437366132470674766274133287238519484575664551301019993719964615142502966689489659862019335819551780437912257340388165594958461072734468730172532481219188011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 353802461770753811075179005746783819080240897378564966138812713502744923290536818813418717178351211159176936337569160751067862595325701328423504753749541559019593793536 rfl
  have hInt115 : (221004545777437366132470674766274133287238519484575664551301019993719964615142502966689489659862019335819551780437912257340388165594958461072734468730172532481219188011 : Int) * 1099511627776 < ((543836936895 : Int)+1) * 446819720007741831609427926313813277994574356571893070952089693451062454572413987433738068702741844009935066567573016676925330628631227507895697408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93017258236988020534248920567029458914333459193328104813276979948317531281877168620319351524390632850758130230003855925857468033305526179472192654250458440980406206463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P07LogY) * q11EdgeS001G012082P07LogP6) / ((1 : Rat) - (q11EdgeS001G012082P07LogY ^ 2))))) + ((q11EdgeS001G012082P07LogK : Rat) * L2.lo))) = N3.frac (543836936895) 1099511627776 := root129_rdn_cert (543836936895 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (446819720007741831609427926313813277994574356571893070952089693451062454572413987433738068702741844009935066567573016676925330628631227507895697408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((543836936898 : Int)-1) * 446819720007741831609427926313813277994574356571893070952089693451062454572413987433738068702741844009935066567573016676925330628631227507895697408000000000000000000000 < (221004545778090144435539438081493966508213449649110622242479596635559541276911729220538086489322201475565498559562444984505573069884085323318101422269833766397806291669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177900356339261156632956173192543833986847021317826343602438009041242160578814128559260115622376173352786118263200075548177841783233983713463198216980927708516417798143 rfl
  have hInt119 : (221004545778090144435539438081493966508213449649110622242479596635559541276911729220538086489322201475565498559562444984505573069884085323318101422269833766397806291669 : Int) * 1099511627776 ≤ (543836936898 : Int) * 446819720007741831609427926313813277994574356571893070952089693451062454572413987433738068702741844009935066567573016676925330628631227507895697408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268919363668480674976471753121269444007727335254066727349651684409820293993599858874477953080365670657148948304372941128747488845397243794432499191019072291483582201856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P07LogY) * q11EdgeS001G012082P07LogP6) / ((1 : Rat) - (q11EdgeS001G012082P07LogY ^ 2))))) + ((q11EdgeS001G012082P07LogUp - q11EdgeS001G012082P07LogDown) / q11EdgeS001G012082P07LogDown)) + ((q11EdgeS001G012082P07LogK : Rat) * L2.hi))) = N3.frac (543836936898) 1099511627776 := root129_rup_cert (543836936898 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G012082P07LogPositive.lo = N3.frac (543836936895) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G012082P07LogPositive.hi = N3.frac (271918468449) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (543836936895 : Int) * 1099511627776 = (543836936895 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P07LogY) * q11EdgeS001G012082P07LogP6) / ((1 : Rat) - (q11EdgeS001G012082P07LogY ^ 2))))) + ((q11EdgeS001G012082P07LogK : Rat) * L2.lo))) = q11EdgeS001G012082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (543836936898 : Int) * 549755813888 = (271918468449 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G012082P07LogY * q11EdgeS001G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P07LogY) * q11EdgeS001G012082P07LogP6) / ((1 : Rat) - (q11EdgeS001G012082P07LogY ^ 2))))) + ((q11EdgeS001G012082P07LogUp - q11EdgeS001G012082P07LogDown) / q11EdgeS001G012082P07LogDown)) + ((q11EdgeS001G012082P07LogK : Rat) * L2.hi))) = q11EdgeS001G012082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G012082P07LogValue : QI := ⟨((543836936895 : Rat) / 1099511627776), ((271918468449 : Rat) / 549755813888)⟩
theorem q11EdgeS001G012082P07LogValue_exact : logI q11EdgeS001G012082P07LogArgument = q11EdgeS001G012082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G012082P07LogArgument q11EdgeS001G012082P07LogK q11EdgeS001G012082P07LogPositive q11EdgeS001G012082P07LogValue q11EdgeS001G012082P07LogK_exact q11EdgeS001G012082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P07LogArgument = N3.frac (642655346386629423524359542240534118611769) (391894142652336502610472147344253844140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391894142652336502610472147344253844140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391894142652336502610472147344253844140624 rfl
  have hInt7 : (0 : Int) * 391894142652336502610472147344253844140625 < (642655346386629423524359542240534118611769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642655346386629423524359542240534118611768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G012082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082P07LogPositive.lo = N3.frac (543836936895) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G012082P07LogPositive.hi = N3.frac (271918468449) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G012082P07LogValue.lo = N3.frac (543836936895) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G012082P07LogValue.hi = N3.frac (271918468449) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (543836936895 : Int) * 1099511627776 = (543836936895 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G012082P07LogPositive.lo = q11EdgeS001G012082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (271918468449 : Int) * 549755813888 = (271918468449 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G012082P07LogPositive.hi = q11EdgeS001G012082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G012082P07AtanMagnitude : Rat := ((799581321371813113387 : Rat) / 57663306356250000000)
def q11EdgeS001G012082P07AtanReduced : Rat := ((57663306356250000000 : Rat) / 799581321371813113387)
def q11EdgeS001G012082P07AtanRatio : Rat := ((57663306356250000000 : Rat) / 799581321371813113387)
def q11EdgeS001G012082P07AtanDown : Rat := ((19823335707 : Rat) / 274877906944)
def q11EdgeS001G012082P07AtanUp : Rat := ((79293342829 : Rat) / 1099511627776)
def q11EdgeS001G012082P07AtanIndex : Nat := 0
theorem q11EdgeS001G012082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G012082P07AtanArgument = q11EdgeS001G012082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G012082P07AtanArgument = N3.frac (799581321371813113387) (57663306356250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57663306356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57663306356249999999 rfl
  have hInt5 : (0 : Int) * 57663306356250000000 ≤ (799581321371813113387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799581321371813113387 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G012082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G012082P07AtanMagnitude = N3.frac (799581321371813113387) (57663306356250000000) := rfl
  have hInt8 : (57663306356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57663306356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (799581321371813113387 : Int) * 57663306356250000000 = (799581321371813113387 : Int) * 57663306356250000000 := rfl
  have hBridge11 : q11EdgeS001G012082P07AtanArgument = q11EdgeS001G012082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G012082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G012082P07AtanMagnitude = q11EdgeS001G012082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G012082P07AtanMagnitude = N3.frac (799581321371813113387) (57663306356250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57663306356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57663306356249999999 rfl
  have hInt5 : (1 : Int) * 57663306356250000000 < (799581321371813113387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 741918015015563113386 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G012082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57663306356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (799581321371813113387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (799581321371813113387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57663306356250000000 * (799581321371813113387 : Int) = (57663306356250000000 : Int) * 1 * (799581321371813113387 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G012082P07AtanMagnitude) = N3.frac (57663306356250000000) (799581321371813113387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G012082P07AtanReduced = N3.frac (57663306356250000000) (799581321371813113387) := rfl
  have hInt14 : (799581321371813113387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (799581321371813113387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57663306356250000000 : Int) * 799581321371813113387 = (57663306356250000000 : Int) * 799581321371813113387 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G012082P07AtanMagnitude) = q11EdgeS001G012082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G012082P07AtanIndex_exact : atIdx q11EdgeS001G012082P07AtanReduced = q11EdgeS001G012082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G012082P07AtanReduced = N3.frac (57663306356250000000) (799581321371813113387) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (799581321371813113387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 799581321371813113386 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (57663306356250000000 : Int) * 8 < (1 : Int) * 799581321371813113387 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338274870521813113386 rfl
  have hBridge13 : q11EdgeS001G012082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G012082P07AtanIndex]
theorem q11EdgeS001G012082P07AtanRatio_exact : (q11EdgeS001G012082P07AtanReduced - (q11EdgeS001G012082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G012082P07AtanReduced * ((q11EdgeS001G012082P07AtanIndex : Rat) / 4)) = q11EdgeS001G012082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G012082P07AtanReduced = N3.frac (57663306356250000000) (799581321371813113387) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G012082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G012082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G012082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G012082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (799581321371813113387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (799581321371813113387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57663306356250000000 : Int) * 1 - (0 : Int) * 799581321371813113387) * (799581321371813113387 : Int) = (57663306356250000000 : Int) * 799581321371813113387 * 1 := rfl
  have hBridge16 : (q11EdgeS001G012082P07AtanReduced - ((q11EdgeS001G012082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (57663306356250000000) (799581321371813113387) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (799581321371813113387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57663306356250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 799581321371813113387 * 1 := rfl
  have hBridge22 : (q11EdgeS001G012082P07AtanReduced * ((q11EdgeS001G012082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G012082P07AtanReduced * ((q11EdgeS001G012082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (799581321371813113387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (799581321371813113387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (57663306356250000000 : Int) * 1 * (799581321371813113387 : Int) = (57663306356250000000 : Int) * 799581321371813113387 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082P07AtanReduced - ((q11EdgeS001G012082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082P07AtanReduced * ((q11EdgeS001G012082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (57663306356250000000) (799581321371813113387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G012082P07AtanRatio = N3.frac (57663306356250000000) (799581321371813113387) := rfl
  have hInt35 : (799581321371813113387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (799581321371813113387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (57663306356250000000 : Int) * 799581321371813113387 = (57663306356250000000 : Int) * 799581321371813113387 := rfl
  have hBridge38 : ((q11EdgeS001G012082P07AtanReduced - ((q11EdgeS001G012082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082P07AtanReduced * ((q11EdgeS001G012082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G012082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G012082P07AtanDown_exact : rdn q11EdgeS001G012082P07AtanRatio = q11EdgeS001G012082P07AtanDown := by
  have hBridge1 : q11EdgeS001G012082P07AtanRatio = N3.frac (57663306356250000000) (799581321371813113387) := rfl
  have hInt2 : 0 < (799581321371813113387 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (79293342828 : Int) * 799581321371813113387 ≤ (57663306356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306184395458572761564 rfl
  have hInt4 : (57663306356250000000 : Int) * 1099511627776 < ((79293342828 : Int)+1) * 799581321371813113387 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 493396925913240351822 rfl
  have hBridge5 : (rdn q11EdgeS001G012082P07AtanRatio) = N3.frac (79293342828) 1099511627776 := root129_rdn_cert (79293342828 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082P07AtanDown = N3.frac (19823335707) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79293342828 : Int) * 274877906944 = (19823335707 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G012082P07AtanRatio) = q11EdgeS001G012082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G012082P07AtanUp_exact : rup q11EdgeS001G012082P07AtanRatio = q11EdgeS001G012082P07AtanUp := by
  have hBridge1 : q11EdgeS001G012082P07AtanRatio = N3.frac (57663306356250000000) (799581321371813113387) := rfl
  have hInt2 : 0 < (799581321371813113387 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((79293342829 : Int)-1) * 799581321371813113387 < (57663306356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306184395458572761563 rfl
  have hInt4 : (57663306356250000000 : Int) * 1099511627776 ≤ (79293342829 : Int) * 799581321371813113387 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 493396925913240351823 rfl
  have hBridge5 : (rup q11EdgeS001G012082P07AtanRatio) = N3.frac (79293342829) 1099511627776 := root129_rup_cert (79293342829 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082P07AtanUp = N3.frac (79293342829) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79293342829 : Int) * 1099511627776 = (79293342829 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G012082P07AtanRatio) = q11EdgeS001G012082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G012082P07AtanH0 : Rat := ((135210317932288220895208165411194392566720711258684074376753724338531271703257234756186369492238321000955900146191971 : Rat) / (55 * 2 ^ 380))
def q11EdgeS001G012082P07AtanH1 : Rat := ((1787018562383257677473503760410020489492487391994763523030345984262288292802997287610437893423 : Rat) / (165 * 2 ^ 304))
def q11EdgeS001G012082P07AtanH2 : Rat := ((4727394651097960887931468349514266270764486199368572804535345752944531 : Rat) / (55 * 2 ^ 228))
def q11EdgeS001G012082P07AtanH3 : Rat := ((62545951562747723166291135606776933688558974871 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G012082P07AtanH4 : Rat := ((827599819238085766901855 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G012082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082P07AtanP1 : Rat := ((392964638552421189849 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G012082P07AtanP2 : Rat := ((154421207152635030090252290318184900642801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G012082P07AtanP3 : Rat := ((60682073853563782338712651271651522372333347886119973356127049 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G012082P07AtanP4 : Rat := ((23845909218477020177333607621549274901588012179613831792172155525649144222993125601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G012082P07AtanP5 : Rat := ((9370599096992670688806910106262764313376964165219982457860799189786301914324465168059964466651923224249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G012082P07AtanP6 : Rat := ((3682314087169369228638874181349028398400356569364200648337876940207437620757024540862960604120977403469317215725829029448401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G012082P07AtanH6_exact : hsum (-q11EdgeS001G012082P07AtanDown ^ 2) 6 0 = q11EdgeS001G012082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G012082P07AtanDown = N3.frac (19823335707) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19823335707 : Int) * (19823335707 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (392964638552421189849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P07AtanDown ^ 2) = (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) := pow_two q11EdgeS001G012082P07AtanDown
  have hBridge8 : (q11EdgeS001G012082P07AtanDown ^ 2) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P07AtanDown ^ 2)) = N3.frac (-392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G012082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G012082P07AtanH5_exact : hsum (-q11EdgeS001G012082P07AtanDown ^ 2) 5 1 = q11EdgeS001G012082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G012082P07AtanDown = N3.frac (19823335707) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19823335707 : Int) * (19823335707 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (392964638552421189849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P07AtanDown ^ 2) = (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) := pow_two q11EdgeS001G012082P07AtanDown
  have hBridge8 : (q11EdgeS001G012082P07AtanDown ^ 2) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P07AtanDown ^ 2)) = N3.frac (-392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-392964638552421189849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P07AtanDown ^ 2)) * q11EdgeS001G012082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082P07AtanDown ^ 2)) * q11EdgeS001G012082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082P07AtanDown ^ 2)) * q11EdgeS001G012082P07AtanH6)) = q11EdgeS001G012082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P07AtanDown ^ 2) 5 0 q11EdgeS001G012082P07AtanH6 q11EdgeS001G012082P07AtanH5 q11EdgeS001G012082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_904d57734297484e : q11EdgeS001G012082P07AtanH4 = N3.frac (827599819238085766901855) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G012082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P07AtanH4_exact : hsum (-q11EdgeS001G012082P07AtanDown ^ 2) 4 2 = q11EdgeS001G012082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G012082P07AtanDown = N3.frac (19823335707) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19823335707 : Int) * (19823335707 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (392964638552421189849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P07AtanDown ^ 2) = (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) := pow_two q11EdgeS001G012082P07AtanDown
  have hBridge8 : (q11EdgeS001G012082P07AtanDown ^ 2) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P07AtanDown ^ 2)) = N3.frac (-392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P07AtanH4 = N3.frac (827599819238085766901855) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_904d57734297484e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-392964638552421189849 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-392964638552421189849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P07AtanDown ^ 2)) * q11EdgeS001G012082P07AtanH5) = N3.frac (-392964638552421189849) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-392964638552421189849 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827599819238085766901855 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082P07AtanDown ^ 2)) * q11EdgeS001G012082P07AtanH5)) = N3.frac (827599819238085766901855) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827599819238085766901855 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827599819238085766901855 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082P07AtanDown ^ 2)) * q11EdgeS001G012082P07AtanH5)) = q11EdgeS001G012082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P07AtanDown ^ 2) 4 1 q11EdgeS001G012082P07AtanH5 q11EdgeS001G012082P07AtanH4 q11EdgeS001G012082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5cecb707d6140782 : q11EdgeS001G012082P07AtanH3 = N3.frac (62545951562747723166291135606776933688558974871) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G012082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P07AtanH3_exact : hsum (-q11EdgeS001G012082P07AtanDown ^ 2) 3 3 = q11EdgeS001G012082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G012082P07AtanDown = N3.frac (19823335707) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19823335707 : Int) * (19823335707 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (392964638552421189849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P07AtanDown ^ 2) = (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) := pow_two q11EdgeS001G012082P07AtanDown
  have hBridge8 : (q11EdgeS001G012082P07AtanDown ^ 2) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P07AtanDown ^ 2)) = N3.frac (-392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P07AtanH3 = N3.frac (62545951562747723166291135606776933688558974871) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5cecb707d6140782
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P07AtanH4 = N3.frac (827599819238085766901855) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_904d57734297484e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-392964638552421189849 : Int) * (827599819238085766901855 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-36135273759215942896206721285836044611696655 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P07AtanDown ^ 2)) * q11EdgeS001G012082P07AtanH4) = N3.frac (-36135273759215942896206721285836044611696655) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-36135273759215942896206721285836044611696655 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62545951562747723166291135606776933688558974871 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082P07AtanDown ^ 2)) * q11EdgeS001G012082P07AtanH4)) = N3.frac (62545951562747723166291135606776933688558974871) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62545951562747723166291135606776933688558974871 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62545951562747723166291135606776933688558974871 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082P07AtanDown ^ 2)) * q11EdgeS001G012082P07AtanH4)) = q11EdgeS001G012082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P07AtanDown ^ 2) 3 2 q11EdgeS001G012082P07AtanH4 q11EdgeS001G012082P07AtanH3 q11EdgeS001G012082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4cf2a5e59afcc725 : q11EdgeS001G012082P07AtanH2 = N3.frac (4727394651097960887931468349514266270764486199368572804535345752944531) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G012082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P07AtanH2_exact : hsum (-q11EdgeS001G012082P07AtanDown ^ 2) 2 4 = q11EdgeS001G012082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G012082P07AtanDown = N3.frac (19823335707) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19823335707 : Int) * (19823335707 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (392964638552421189849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P07AtanDown ^ 2) = (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) := pow_two q11EdgeS001G012082P07AtanDown
  have hBridge8 : (q11EdgeS001G012082P07AtanDown ^ 2) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P07AtanDown ^ 2)) = N3.frac (-392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P07AtanH2 = N3.frac (4727394651097960887931468349514266270764486199368572804535345752944531) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4cf2a5e59afcc725
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P07AtanH3 = N3.frac (62545951562747723166291135606776933688558974871) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5cecb707d6140782
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-392964638552421189849 : Int) * (62545951562747723166291135606776933688558974871 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-3511192464110343185985261160237745559130243799713590427777930183497 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P07AtanDown ^ 2)) * q11EdgeS001G012082P07AtanH3) = N3.frac (-3511192464110343185985261160237745559130243799713590427777930183497) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-3511192464110343185985261160237745559130243799713590427777930183497 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4727394651097960887931468349514266270764486199368572804535345752944531 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082P07AtanDown ^ 2)) * q11EdgeS001G012082P07AtanH3)) = N3.frac (4727394651097960887931468349514266270764486199368572804535345752944531) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4727394651097960887931468349514266270764486199368572804535345752944531 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4727394651097960887931468349514266270764486199368572804535345752944531 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082P07AtanDown ^ 2)) * q11EdgeS001G012082P07AtanH3)) = q11EdgeS001G012082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P07AtanDown ^ 2) 2 3 q11EdgeS001G012082P07AtanH3 q11EdgeS001G012082P07AtanH2 q11EdgeS001G012082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2313283acff1a4df : q11EdgeS001G012082P07AtanH1 = N3.frac (1787018562383257677473503760410020489492487391994763523030345984262288292802997287610437893423) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G012082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P07AtanH1_exact : hsum (-q11EdgeS001G012082P07AtanDown ^ 2) 1 5 = q11EdgeS001G012082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G012082P07AtanDown = N3.frac (19823335707) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19823335707 : Int) * (19823335707 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (392964638552421189849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P07AtanDown ^ 2) = (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) := pow_two q11EdgeS001G012082P07AtanDown
  have hBridge8 : (q11EdgeS001G012082P07AtanDown ^ 2) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P07AtanDown ^ 2)) = N3.frac (-392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P07AtanH1 = N3.frac (1787018562383257677473503760410020489492487391994763523030345984262288292802997287610437893423) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2313283acff1a4df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P07AtanH2 = N3.frac (4727394651097960887931468349514266270764486199368572804535345752944531) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4cf2a5e59afcc725
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-392964638552421189849 : Int) * (4727394651097960887931468349514266270764486199368572804535345752944531 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-1857698930363359480909481796744097410934931477086792509819203723189083662913004610317265819 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P07AtanDown ^ 2)) * q11EdgeS001G012082P07AtanH2) = N3.frac (-1857698930363359480909481796744097410934931477086792509819203723189083662913004610317265819) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-1857698930363359480909481796744097410934931477086792509819203723189083662913004610317265819 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1787018562383257677473503760410020489492487391994763523030345984262288292802997287610437893423 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082P07AtanDown ^ 2)) * q11EdgeS001G012082P07AtanH2)) = N3.frac (1787018562383257677473503760410020489492487391994763523030345984262288292802997287610437893423) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1787018562383257677473503760410020489492487391994763523030345984262288292802997287610437893423 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1787018562383257677473503760410020489492487391994763523030345984262288292802997287610437893423 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082P07AtanDown ^ 2)) * q11EdgeS001G012082P07AtanH2)) = q11EdgeS001G012082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P07AtanDown ^ 2) 1 4 q11EdgeS001G012082P07AtanH2 q11EdgeS001G012082P07AtanH1 q11EdgeS001G012082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7355598bfbcc117a : q11EdgeS001G012082P07AtanH0 = N3.frac (135210317932288220895208165411194392566720711258684074376753724338531271703257234756186369492238321000955900146191971) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G012082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P07AtanH0_exact : hsum (-q11EdgeS001G012082P07AtanDown ^ 2) 0 6 = q11EdgeS001G012082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G012082P07AtanDown = N3.frac (19823335707) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19823335707 : Int) * (19823335707 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (392964638552421189849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P07AtanDown ^ 2) = (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) := pow_two q11EdgeS001G012082P07AtanDown
  have hBridge8 : (q11EdgeS001G012082P07AtanDown ^ 2) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P07AtanDown ^ 2)) = N3.frac (-392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P07AtanH0 = N3.frac (135210317932288220895208165411194392566720711258684074376753724338531271703257234756186369492238321000955900146191971) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7355598bfbcc117a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P07AtanH1 = N3.frac (1787018562383257677473503760410020489492487391994763523030345984262288292802997287610437893423) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2313283acff1a4df
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-392964638552421189849 : Int) * (1787018562383257677473503760410020489492487391994763523030345984262288292802997287610437893423 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-234078367817801397001034933049279888240892483540898544318534238563396886264426720550170758928576514316883570487709 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P07AtanDown ^ 2)) * q11EdgeS001G012082P07AtanH1) = N3.frac (-234078367817801397001034933049279888240892483540898544318534238563396886264426720550170758928576514316883570487709) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-234078367817801397001034933049279888240892483540898544318534238563396886264426720550170758928576514316883570487709 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (135210317932288220895208165411194392566720711258684074376753724338531271703257234756186369492238321000955900146191971 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082P07AtanDown ^ 2)) * q11EdgeS001G012082P07AtanH1)) = N3.frac (135210317932288220895208165411194392566720711258684074376753724338531271703257234756186369492238321000955900146191971) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (135210317932288220895208165411194392566720711258684074376753724338531271703257234756186369492238321000955900146191971 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (135210317932288220895208165411194392566720711258684074376753724338531271703257234756186369492238321000955900146191971 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082P07AtanDown ^ 2)) * q11EdgeS001G012082P07AtanH1)) = q11EdgeS001G012082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P07AtanDown ^ 2) 0 5 q11EdgeS001G012082P07AtanH1 q11EdgeS001G012082P07AtanH0 q11EdgeS001G012082P07AtanH1_exact hBridge33
theorem q11EdgeS001G012082P07AtanP0_exact : (q11EdgeS001G012082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G012082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G012082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b586e44664b14ba2 : q11EdgeS001G012082P07AtanP1 = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G012082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P07AtanP1_exact : (q11EdgeS001G012082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G012082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G012082P07AtanP1 = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b586e44664b14ba2
  have hBridge2 : q11EdgeS001G012082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082P07AtanDown = N3.frac (19823335707) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19823335707 : Int) * (19823335707 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (392964638552421189849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P07AtanDown ^ 2) = (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) := pow_two q11EdgeS001G012082P07AtanDown
  have hBridge10 : (q11EdgeS001G012082P07AtanDown ^ 2) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (392964638552421189849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (392964638552421189849 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P07AtanP0 * (q11EdgeS001G012082P07AtanDown ^ 2)) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (392964638552421189849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (392964638552421189849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P07AtanP0 * (q11EdgeS001G012082P07AtanDown ^ 2)) = q11EdgeS001G012082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P07AtanDown ^ 2) 0 q11EdgeS001G012082P07AtanP0 q11EdgeS001G012082P07AtanP1 q11EdgeS001G012082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f5d941a00e715ee5 : q11EdgeS001G012082P07AtanP2 = N3.frac (154421207152635030090252290318184900642801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G012082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P07AtanP2_exact : (q11EdgeS001G012082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G012082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G012082P07AtanP2 = N3.frac (154421207152635030090252290318184900642801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f5d941a00e715ee5
  have hBridge2 : q11EdgeS001G012082P07AtanP1 = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b586e44664b14ba2
  have hBridge3 : q11EdgeS001G012082P07AtanDown = N3.frac (19823335707) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19823335707 : Int) * (19823335707 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (392964638552421189849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P07AtanDown ^ 2) = (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) := pow_two q11EdgeS001G012082P07AtanDown
  have hBridge10 : (q11EdgeS001G012082P07AtanDown ^ 2) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (392964638552421189849 : Int) * (392964638552421189849 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (154421207152635030090252290318184900642801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P07AtanP1 * (q11EdgeS001G012082P07AtanDown ^ 2)) = N3.frac (154421207152635030090252290318184900642801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154421207152635030090252290318184900642801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (154421207152635030090252290318184900642801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P07AtanP1 * (q11EdgeS001G012082P07AtanDown ^ 2)) = q11EdgeS001G012082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P07AtanDown ^ 2) 1 q11EdgeS001G012082P07AtanP1 q11EdgeS001G012082P07AtanP2 q11EdgeS001G012082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1b4e8dc8d844acfe : q11EdgeS001G012082P07AtanP3 = N3.frac (60682073853563782338712651271651522372333347886119973356127049) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G012082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P07AtanP3_exact : (q11EdgeS001G012082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G012082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G012082P07AtanP3 = N3.frac (60682073853563782338712651271651522372333347886119973356127049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1b4e8dc8d844acfe
  have hBridge2 : q11EdgeS001G012082P07AtanP2 = N3.frac (154421207152635030090252290318184900642801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f5d941a00e715ee5
  have hBridge3 : q11EdgeS001G012082P07AtanDown = N3.frac (19823335707) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19823335707 : Int) * (19823335707 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (392964638552421189849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P07AtanDown ^ 2) = (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) := pow_two q11EdgeS001G012082P07AtanDown
  have hBridge10 : (q11EdgeS001G012082P07AtanDown ^ 2) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154421207152635030090252290318184900642801 : Int) * (392964638552421189849 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (60682073853563782338712651271651522372333347886119973356127049 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P07AtanP2 * (q11EdgeS001G012082P07AtanDown ^ 2)) = N3.frac (60682073853563782338712651271651522372333347886119973356127049) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60682073853563782338712651271651522372333347886119973356127049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (60682073853563782338712651271651522372333347886119973356127049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P07AtanP2 * (q11EdgeS001G012082P07AtanDown ^ 2)) = q11EdgeS001G012082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P07AtanDown ^ 2) 2 q11EdgeS001G012082P07AtanP2 q11EdgeS001G012082P07AtanP3 q11EdgeS001G012082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fe9c92890f900810 : q11EdgeS001G012082P07AtanP4 = N3.frac (23845909218477020177333607621549274901588012179613831792172155525649144222993125601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G012082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P07AtanP4_exact : (q11EdgeS001G012082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G012082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G012082P07AtanP4 = N3.frac (23845909218477020177333607621549274901588012179613831792172155525649144222993125601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fe9c92890f900810
  have hBridge2 : q11EdgeS001G012082P07AtanP3 = N3.frac (60682073853563782338712651271651522372333347886119973356127049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1b4e8dc8d844acfe
  have hBridge3 : q11EdgeS001G012082P07AtanDown = N3.frac (19823335707) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19823335707 : Int) * (19823335707 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (392964638552421189849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P07AtanDown ^ 2) = (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) := pow_two q11EdgeS001G012082P07AtanDown
  have hBridge10 : (q11EdgeS001G012082P07AtanDown ^ 2) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60682073853563782338712651271651522372333347886119973356127049 : Int) * (392964638552421189849 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (23845909218477020177333607621549274901588012179613831792172155525649144222993125601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P07AtanP3 * (q11EdgeS001G012082P07AtanDown ^ 2)) = N3.frac (23845909218477020177333607621549274901588012179613831792172155525649144222993125601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23845909218477020177333607621549274901588012179613831792172155525649144222993125601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (23845909218477020177333607621549274901588012179613831792172155525649144222993125601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P07AtanP3 * (q11EdgeS001G012082P07AtanDown ^ 2)) = q11EdgeS001G012082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P07AtanDown ^ 2) 3 q11EdgeS001G012082P07AtanP3 q11EdgeS001G012082P07AtanP4 q11EdgeS001G012082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c775e0cff021aaa3 : q11EdgeS001G012082P07AtanP5 = N3.frac (9370599096992670688806910106262764313376964165219982457860799189786301914324465168059964466651923224249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G012082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P07AtanP5_exact : (q11EdgeS001G012082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G012082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G012082P07AtanP5 = N3.frac (9370599096992670688806910106262764313376964165219982457860799189786301914324465168059964466651923224249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c775e0cff021aaa3
  have hBridge2 : q11EdgeS001G012082P07AtanP4 = N3.frac (23845909218477020177333607621549274901588012179613831792172155525649144222993125601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fe9c92890f900810
  have hBridge3 : q11EdgeS001G012082P07AtanDown = N3.frac (19823335707) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19823335707 : Int) * (19823335707 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (392964638552421189849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P07AtanDown ^ 2) = (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) := pow_two q11EdgeS001G012082P07AtanDown
  have hBridge10 : (q11EdgeS001G012082P07AtanDown ^ 2) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23845909218477020177333607621549274901588012179613831792172155525649144222993125601 : Int) * (392964638552421189849 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (9370599096992670688806910106262764313376964165219982457860799189786301914324465168059964466651923224249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P07AtanP4 * (q11EdgeS001G012082P07AtanDown ^ 2)) = N3.frac (9370599096992670688806910106262764313376964165219982457860799189786301914324465168059964466651923224249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9370599096992670688806910106262764313376964165219982457860799189786301914324465168059964466651923224249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (9370599096992670688806910106262764313376964165219982457860799189786301914324465168059964466651923224249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P07AtanP4 * (q11EdgeS001G012082P07AtanDown ^ 2)) = q11EdgeS001G012082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P07AtanDown ^ 2) 4 q11EdgeS001G012082P07AtanP4 q11EdgeS001G012082P07AtanP5 q11EdgeS001G012082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2bd6f523a9e804c7 : q11EdgeS001G012082P07AtanP6 = N3.frac (3682314087169369228638874181349028398400356569364200648337876940207437620757024540862960604120977403469317215725829029448401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G012082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P07AtanP6_exact : (q11EdgeS001G012082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G012082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G012082P07AtanP6 = N3.frac (3682314087169369228638874181349028398400356569364200648337876940207437620757024540862960604120977403469317215725829029448401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2bd6f523a9e804c7
  have hBridge2 : q11EdgeS001G012082P07AtanP5 = N3.frac (9370599096992670688806910106262764313376964165219982457860799189786301914324465168059964466651923224249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c775e0cff021aaa3
  have hBridge3 : q11EdgeS001G012082P07AtanDown = N3.frac (19823335707) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19823335707 : Int) * (19823335707 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (392964638552421189849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P07AtanDown ^ 2) = (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanDown) := pow_two q11EdgeS001G012082P07AtanDown
  have hBridge10 : (q11EdgeS001G012082P07AtanDown ^ 2) = N3.frac (392964638552421189849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9370599096992670688806910106262764313376964165219982457860799189786301914324465168059964466651923224249 : Int) * (392964638552421189849 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (3682314087169369228638874181349028398400356569364200648337876940207437620757024540862960604120977403469317215725829029448401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P07AtanP5 * (q11EdgeS001G012082P07AtanDown ^ 2)) = N3.frac (3682314087169369228638874181349028398400356569364200648337876940207437620757024540862960604120977403469317215725829029448401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3682314087169369228638874181349028398400356569364200648337876940207437620757024540862960604120977403469317215725829029448401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (3682314087169369228638874181349028398400356569364200648337876940207437620757024540862960604120977403469317215725829029448401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P07AtanP5 * (q11EdgeS001G012082P07AtanDown ^ 2)) = q11EdgeS001G012082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P07AtanDown ^ 2) 5 q11EdgeS001G012082P07AtanP5 q11EdgeS001G012082P07AtanP6 q11EdgeS001G012082P07AtanP5_exact hBridge19
def q11EdgeS001G012082P07AtanSeries : QI := ⟨((2632749824804100651046606140383687542848482713824249059919851336973048458796580869783782279894292451379464515802753255281846702900210866531453214683811 : Rat) / (715 * 2 ^ 494)), ((2632749824837368820602689254798659142142010217140960462934009942443439418277563356068090566929083669900955451185711840951329998043786790482604930338141 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS001G012082P07AtanShifted : QI := ⟨((2632749824804100651046606140383687542848482713824249059919851336973048458796580869783782279894292451379464515802753255281846702900210866531453214683811 : Rat) / (715 * 2 ^ 494)), ((2632749824837368820602689254798659142142010217140960462934009942443439418277563356068090566929083669900955451185711840951329998043786790482604930338141 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS001G012082P07AtanPositive : QI := ⟨((1045439368632391796296833257842185908405448439309554029042417545066912135469307412582822821968797692031264853292030667508341630311640352554005169871604465915261985751 : Rat) / (13637542724609375 * 2 ^ 494)), ((1045439368633026336277510531933962186883380330208028542561847898131660475727066997296740616402741127437676474399064890839751725641206618609926385135814171589959638057 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS001G012082P07AtanValue : QI := ⟨((1647952520073 : Rat) / 1099511627776), ((1647952520075 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f95f610728e8ac60 : q11EdgeS001G012082P07AtanSeries.lo = N3.frac (2632749824804100651046606140383687542848482713824249059919851336973048458796580869783782279894292451379464515802753255281846702900210866531453214683811) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G012082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_965e0744e5d534e0 : q11EdgeS001G012082P07AtanSeries.hi = N3.frac (2632749824837368820602689254798659142142010217140960462934009942443439418277563356068090566929083669900955451185711840951329998043786790482604930338141) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G012082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P07AtanSeries_exact : atser q11EdgeS001G012082P07AtanRatio = q11EdgeS001G012082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G012082P07AtanRatio q11EdgeS001G012082P07AtanDown q11EdgeS001G012082P07AtanUp q11EdgeS001G012082P07AtanH0 q11EdgeS001G012082P07AtanP6 q11EdgeS001G012082P07AtanSeries
    q11EdgeS001G012082P07AtanDown_exact q11EdgeS001G012082P07AtanUp_exact q11EdgeS001G012082P07AtanH0_exact q11EdgeS001G012082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P07AtanDown = N3.frac (19823335707) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G012082P07AtanUp = N3.frac (79293342829) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G012082P07AtanH0 = N3.frac (135210317932288220895208165411194392566720711258684074376753724338531271703257234756186369492238321000955900146191971) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7355598bfbcc117a
  have hBridge7 : q11EdgeS001G012082P07AtanP6 = N3.frac (3682314087169369228638874181349028398400356569364200648337876940207437620757024540862960604120977403469317215725829029448401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2bd6f523a9e804c7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (19823335707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19823335707 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G012082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (19823335707 : Int) * (135210317932288220895208165411194392566720711258684074376753724338531271703257234756186369492238321000955900146191971 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (2680319523421951497487483530593692139686050055390708925424945874425241914291297849948390697502183368051977076500333818801008497 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanH0) = N3.frac (2680319523421951497487483530593692139686050055390708925424945874425241914291297849948390697502183368051977076500333818801008497) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19823335707 : Int) * (3682314087169369228638874181349028398400356569364200648337876940207437620757024540862960604120977403469317215725829029448401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (72995748328573667586744041567416588079766810063009380999708786149386002174527848951964007537405662709933461641407648521641642057354507 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanP6) = N3.frac (72995748328573667586744041567416588079766810063009380999708786149386002174527848951964007537405662709933461641407648521641642057354507) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (72995748328573667586744041567416588079766810063009380999708786149386002174527848951964007537405662709933461641407648521641642057354507 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (72995748328573667586744041567416588079766810063009380999708786149386002174527848951964007537405662709933461641407648521641642057354507 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanP6) / (13 : Rat)) = N3.frac (72995748328573667586744041567416588079766810063009380999708786149386002174527848951964007537405662709933461641407648521641642057354507) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((2680319523421951497487483530593692139686050055390708925424945874425241914291297849948390697502183368051977076500333818801008497 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (72995748328573667586744041567416588079766810063009380999708786149386002174527848951964007537405662709933461641407648521641642057354507 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (2632749824804100651046606140383687542848482713824249059919851336973048458796580869783782279894292451379464515802753255281846702900210866531453214683811 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanH0) - ((q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanP6) / (13 : Rat))) = N3.frac (2632749824804100651046606140383687542848482713824249059919851336973048458796580869783782279894292451379464515802753255281846702900210866531453214683811) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((2680319523421951497487483530593692139686050055390708925424945874425241914291297849948390697502183368051977076500333818801008497 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (72995748328573667586744041567416588079766810063009380999708786149386002174527848951964007537405662709933461641407648521641642057354507 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (2632749824804108680578922283487122084693055129648937834268958268004958426763057302244021477957677167420293630425651347962627257741548247112079523679581 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanH0) + ((q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanP6) / (13 : Rat))) = N3.frac (2632749824804108680578922283487122084693055129648937834268958268004958426763057302244021477957677167420293630425651347962627257741548247112079523679581) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((79293342829 : Int) * 274877906944 - (19823335707 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G012082P07AtanUp - q11EdgeS001G012082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((2632749824804108680578922283487122084693055129648937834268958268004958426763057302244021477957677167420293630425651347962627257741548247112079523679581 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 494 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (2632749824837368820602689254798659142142010217140960462934009942443439418277563356068090566929083669900955451185711840951329998043786790482604930338141 : Int) * ((715 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanH0) + ((q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G012082P07AtanUp - q11EdgeS001G012082P07AtanDown)) = N3.frac (2632749824837368820602689254798659142142010217140960462934009942443439418277563356068090566929083669900955451185711840951329998043786790482604930338141) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G012082P07AtanSeries.lo = N3.frac (2632749824804100651046606140383687542848482713824249059919851336973048458796580869783782279894292451379464515802753255281846702900210866531453214683811) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f95f610728e8ac60
  have hBridge52 : q11EdgeS001G012082P07AtanSeries.hi = N3.frac (2632749824837368820602689254798659142142010217140960462934009942443439418277563356068090566929083669900955451185711840951329998043786790482604930338141) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_965e0744e5d534e0
  have hInt53 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (2632749824804100651046606140383687542848482713824249059919851336973048458796580869783782279894292451379464515802753255281846702900210866531453214683811 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (2632749824804100651046606140383687542848482713824249059919851336973048458796580869783782279894292451379464515802753255281846702900210866531453214683811 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanH0) - ((q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanP6) / (13 : Rat))) = q11EdgeS001G012082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (2632749824837368820602689254798659142142010217140960462934009942443439418277563356068090566929083669900955451185711840951329998043786790482604930338141 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (2632749824837368820602689254798659142142010217140960462934009942443439418277563356068090566929083669900955451185711840951329998043786790482604930338141 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanH0) + ((q11EdgeS001G012082P07AtanDown * q11EdgeS001G012082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G012082P07AtanUp - q11EdgeS001G012082P07AtanDown)) = q11EdgeS001G012082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_21bdc5ec3f899343 : q11EdgeS001G012082P07AtanShifted.lo = N3.frac (2632749824804100651046606140383687542848482713824249059919851336973048458796580869783782279894292451379464515802753255281846702900210866531453214683811) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G012082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38e67b2bf90536f1 : q11EdgeS001G012082P07AtanShifted.hi = N3.frac (2632749824837368820602689254798659142142010217140960462934009942443439418277563356068090566929083669900955451185711840951329998043786790482604930338141) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G012082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P07AtanShifted_exact : atanS q11EdgeS001G012082P07AtanReduced = q11EdgeS001G012082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G012082P07AtanReduced q11EdgeS001G012082P07AtanRatio q11EdgeS001G012082P07AtanIndex q11EdgeS001G012082P07AtanSeries q11EdgeS001G012082P07AtanShifted
    q11EdgeS001G012082P07AtanIndex_exact q11EdgeS001G012082P07AtanRatio_exact q11EdgeS001G012082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P07AtanSeries.lo = N3.frac (2632749824804100651046606140383687542848482713824249059919851336973048458796580869783782279894292451379464515802753255281846702900210866531453214683811) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f95f610728e8ac60
  have hBridge5 : q11EdgeS001G012082P07AtanSeries.hi = N3.frac (2632749824837368820602689254798659142142010217140960462934009942443439418277563356068090566929083669900955451185711840951329998043786790482604930338141) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_965e0744e5d534e0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (2632749824804100651046606140383687542848482713824249059919851336973048458796580869783782279894292451379464515802753255281846702900210866531453214683811 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (2632749824804100651046606140383687542848482713824249059919851336973048458796580869783782279894292451379464515802753255281846702900210866531453214683811 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G012082P07AtanSeries.lo) = N3.frac (2632749824804100651046606140383687542848482713824249059919851336973048458796580869783782279894292451379464515802753255281846702900210866531453214683811) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (2632749824837368820602689254798659142142010217140960462934009942443439418277563356068090566929083669900955451185711840951329998043786790482604930338141 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (2632749824837368820602689254798659142142010217140960462934009942443439418277563356068090566929083669900955451185711840951329998043786790482604930338141 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G012082P07AtanSeries.hi) = N3.frac (2632749824837368820602689254798659142142010217140960462934009942443439418277563356068090566929083669900955451185711840951329998043786790482604930338141) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G012082P07AtanShifted.lo = N3.frac (2632749824804100651046606140383687542848482713824249059919851336973048458796580869783782279894292451379464515802753255281846702900210866531453214683811) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_21bdc5ec3f899343
  have hBridge17 : q11EdgeS001G012082P07AtanShifted.hi = N3.frac (2632749824837368820602689254798659142142010217140960462934009942443439418277563356068090566929083669900955451185711840951329998043786790482604930338141) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_38e67b2bf90536f1
  have hInt18 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (2632749824804100651046606140383687542848482713824249059919851336973048458796580869783782279894292451379464515802753255281846702900210866531453214683811 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (2632749824804100651046606140383687542848482713824249059919851336973048458796580869783782279894292451379464515802753255281846702900210866531453214683811 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G012082P07AtanSeries.lo) = q11EdgeS001G012082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (2632749824837368820602689254798659142142010217140960462934009942443439418277563356068090566929083669900955451185711840951329998043786790482604930338141 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (2632749824837368820602689254798659142142010217140960462934009942443439418277563356068090566929083669900955451185711840951329998043786790482604930338141 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G012082P07AtanSeries.hi) = q11EdgeS001G012082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G012082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_54b416f1cb089fa1 : q11EdgeS001G012082P07AtanPositive.lo = N3.frac (1045439368632391796296833257842185908405448439309554029042417545066912135469307412582822821968797692031264853292030667508341630311640352554005169871604465915261985751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G012082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36a0d42c2e62d831 : q11EdgeS001G012082P07AtanPositive.hi = N3.frac (1045439368633026336277510531933962186883380330208028542561847898131660475727066997296740616402741127437676474399064890839751725641206618609926385135814171589959638057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G012082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P07AtanPositive_exact : atanP q11EdgeS001G012082P07AtanMagnitude = q11EdgeS001G012082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G012082P07AtanMagnitude q11EdgeS001G012082P07AtanReduced q11EdgeS001G012082P07AtanShifted q11EdgeS001G012082P07AtanPositive
    q11EdgeS001G012082P07AtanReduced_exact q11EdgeS001G012082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P07AtanMagnitude = N3.frac (799581321371813113387) (57663306356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57663306356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57663306356249999999 rfl
  have hInt7 : (1 : Int) * 57663306356250000000 < (799581321371813113387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 741918015015563113386 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G012082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G012082P07AtanShifted.lo = N3.frac (2632749824804100651046606140383687542848482713824249059919851336973048458796580869783782279894292451379464515802753255281846702900210866531453214683811) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_21bdc5ec3f899343
  have hBridge24 : q11EdgeS001G012082P07AtanShifted.hi = N3.frac (2632749824837368820602689254798659142142010217140960462934009942443439418277563356068090566929083669900955451185711840951329998043786790482604930338141) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_38e67b2bf90536f1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (2632749824837368820602689254798659142142010217140960462934009942443439418277563356068090566929083669900955451185711840951329998043786790482604930338141 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1045439368632391796296833257842185908405448439309554029042417545066912135469307412582822821968797692031264853292030667508341630311640352554005169871604465915261985751 : Int) * 100000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082P07AtanShifted.hi) = N3.frac (1045439368632391796296833257842185908405448439309554029042417545066912135469307412582822821968797692031264853292030667508341630311640352554005169871604465915261985751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (2632749824804100651046606140383687542848482713824249059919851336973048458796580869783782279894292451379464515802753255281846702900210866531453214683811 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1045439368633026336277510531933962186883380330208028542561847898131660475727066997296740616402741127437676474399064890839751725641206618609926385135814171589959638057 : Int) * 200000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082P07AtanShifted.lo) = N3.frac (1045439368633026336277510531933962186883380330208028542561847898131660475727066997296740616402741127437676474399064890839751725641206618609926385135814171589959638057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G012082P07AtanPositive.lo = N3.frac (1045439368632391796296833257842185908405448439309554029042417545066912135469307412582822821968797692031264853292030667508341630311640352554005169871604465915261985751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_54b416f1cb089fa1
  have hBridge46 : q11EdgeS001G012082P07AtanPositive.hi = N3.frac (1045439368633026336277510531933962186883380330208028542561847898131660475727066997296740616402741127437676474399064890839751725641206618609926385135814171589959638057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36a0d42c2e62d831
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (1045439368632391796296833257842185908405448439309554029042417545066912135469307412582822821968797692031264853292030667508341630311640352554005169871604465915261985751 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1045439368632391796296833257842185908405448439309554029042417545066912135469307412582822821968797692031264853292030667508341630311640352554005169871604465915261985751 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082P07AtanShifted.hi) = q11EdgeS001G012082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (1045439368633026336277510531933962186883380330208028542561847898131660475727066997296740616402741127437676474399064890839751725641206618609926385135814171589959638057 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1045439368633026336277510531933962186883380330208028542561847898131660475727066997296740616402741127437676474399064890839751725641206618609926385135814171589959638057 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082P07AtanShifted.lo) = q11EdgeS001G012082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G012082P07AtanValue_exact : atanI q11EdgeS001G012082P07AtanArgument = q11EdgeS001G012082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G012082P07AtanArgument q11EdgeS001G012082P07AtanMagnitude q11EdgeS001G012082P07AtanPositive q11EdgeS001G012082P07AtanValue
    q11EdgeS001G012082P07AtanMagnitude_exact q11EdgeS001G012082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P07AtanArgument = N3.frac (799581321371813113387) (57663306356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57663306356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57663306356249999999 rfl
  have hInt7 : (0 : Int) * 57663306356250000000 ≤ (799581321371813113387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799581321371813113387 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G012082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082P07AtanPositive.lo = N3.frac (1045439368632391796296833257842185908405448439309554029042417545066912135469307412582822821968797692031264853292030667508341630311640352554005169871604465915261985751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_54b416f1cb089fa1
  have hBridge10 : q11EdgeS001G012082P07AtanPositive.hi = N3.frac (1045439368633026336277510531933962186883380330208028542561847898131660475727066997296740616402741127437676474399064890839751725641206618609926385135814171589959638057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36a0d42c2e62d831
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1647952520073 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (1045439368632391796296833257842185908405448439309554029042417545066912135469307412582822821968797692031264853292030667508341630311640352554005169871604465915261985751 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 132383188445533707936906588395834019339599907567568197855847548798699446084912359819223300580804953223495638192696834295142504177912887681927821720815634576127819776 rfl
  have hInt13 : (1045439368632391796296833257842185908405448439309554029042417545066912135469307412582822821968797692031264853292030667508341630311640352554005169871604465915261985751 : Int) * 1099511627776 < ((1647952520073 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 565132503265695806262419042636076577101102489934136293664245334367594551807629020926407594322444034082528191729742458008059152887928088566196389479184365423872180223 rfl
  have hBridge14 : (rdn q11EdgeS001G012082P07AtanPositive.lo) = N3.frac (1647952520073) 1099511627776 := root129_rdn_cert (1647952520073 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1647952520075 : Int)-1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) < (1045439368633026336277510531933962186883380330208028542561847898131660475727066997296740616402741127437676474399064890839751725641206618609926385135814171589959638057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 132551583777725417317028921858292478742249025064449808819592586235957851857892419390491576090709596395629827128888967202681218316302749797115011125495658191867871231 rfl
  have hInt17 : (1045439368633026336277510531933962186883380330208028542561847898131660475727066997296740616402741127437676474399064890839751725641206618609926385135814171589959638057 : Int) * 1099511627776 ≤ (1647952520075 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 564964107933504096882296709173618117698453372437254682700500296930336146034648961355139318812539390910394002793550325100520438749538226451009200074504341808132128768 rfl
  have hBridge18 : (rup q11EdgeS001G012082P07AtanPositive.hi) = N3.frac (1647952520075) 1099511627776 := root129_rup_cert (1647952520075 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G012082P07AtanValue.lo = N3.frac (1647952520073) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G012082P07AtanValue.hi = N3.frac (1647952520075) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1647952520073 : Int) * 1099511627776 = (1647952520073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G012082P07AtanPositive.lo) = q11EdgeS001G012082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1647952520075 : Int) * 1099511627776 = (1647952520075 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G012082P07AtanPositive.hi) = q11EdgeS001G012082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G012082P07 : EV := ⟨⟨((-905253231715 : Rat) / 1099511627776), ((-28289163491 : Rat) / 34359738368)⟩, ⟨((543836936895 : Rat) / 2199023255552), ((271918468449 : Rat) / 1099511627776)⟩, ⟨((1647952520073 : Rat) / 1099511627776), ((1647952520075 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G012082P07AtU_exact : edge q11EdgeS001G012082P07U q11EdgeS001G012082Y = q11EdgeS001G012082P07 := by
  refine q11Edge082_exact q11EdgeS001G012082P07U q11EdgeS001G012082Y q11EdgeS001G012082P07LogArgument q11EdgeS001G012082P07AtanArgument q11EdgeS001G012082P07LogValue q11EdgeS001G012082P07AtanValue q11EdgeS001G012082P07
    q11EdgeS001G012082P07LogArgument_exact q11EdgeS001G012082P07AtanArgument_exact q11EdgeS001G012082P07LogValue_exact q11EdgeS001G012082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P07U = N3.frac (799581321371813113387) (626014490768653455625) := rfl
  have hBridge5 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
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
  have hInt17 : 0 < (626014490768653455625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626014490768653455624 rfl
  have hInt18 : (0 : Int) * 626014490768653455625 ≤ (799581321371813113387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799581321371813113387 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G012082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001623185229845529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001623185229845528 rfl
  have hInt22 : (0 : Int) * 1001623185229845529 ≤ (92261290170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92261290170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G012082P07LogValue.lo = N3.frac (543836936895) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G012082P07LogValue.hi = N3.frac (271918468449) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (543836936895 : Int) * (2199023255552 : Int) = (543836936895 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P07LogValue.lo) = N3.frac (543836936895) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (271918468449 : Int) * (1099511627776 : Int) = (271918468449 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P07LogValue.hi) = N3.frac (271918468449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G012082P07AtanValue.lo = N3.frac (1647952520073) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G012082P07AtanValue.hi = N3.frac (1647952520075) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((543836936895 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1655186318657 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1655186318657) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (626014490768653455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1376620423512811772859782266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (799581321371813113387 : Int) * (-1655186318657 : Int) * (1376620423512811772859782266880000 : Int) = (-1323456063788310984272426254561259 : Int) * 626014490768653455625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1323456063788310984272426254561259) (1376620423512811772859782266880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (92261290170000000 : Int) * (1647952520073 : Int) * (8603877646955073580373639168 : Int) = (1187829887819045332675078125 : Int) * 1001623185229845529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G012082Y * q11EdgeS001G012082P07AtanValue.lo) = N3.frac (1187829887819045332675078125) (8603877646955073580373639168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1376620423512811772859782266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1376620423512811772859782266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1323456063788310984272426254561259 : Int) * 8603877646955073580373639168 + (1187829887819045332675078125 : Int) * 1376620423512811772859782266880000) * (1376620423512811772859782266880000 : Int) = (-1133403281737263731044413754561259 : Int) * 1376620423512811772859782266880000 * 8603877646955073580373639168 := rfl
  have hBridge57 : ((q11EdgeS001G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P07AtanValue.lo)) = N3.frac (-1133403281737263731044413754561259) (1376620423512811772859782266880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((271918468449 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827593159327 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P07LogValue.hi) - (1 : Rat)) = N3.frac (-827593159327) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (626014490768653455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688310211756405886429891133440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (799581321371813113387 : Int) * (-827593159327 : Int) * (688310211756405886429891133440000 : Int) = (-661728031892956120154155407610549 : Int) * 626014490768653455625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P07LogValue.hi) - (1 : Rat))) = N3.frac (-661728031892956120154155407610549) (688310211756405886429891133440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (92261290170000000 : Int) * (1647952520075 : Int) * (8603877646955073580373639168 : Int) = (1187829887820486915333984375 : Int) * 1001623185229845529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G012082Y * q11EdgeS001G012082P07AtanValue.hi) = N3.frac (1187829887820486915333984375) (8603877646955073580373639168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688310211756405886429891133440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688310211756405886429891133440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-661728031892956120154155407610549 : Int) * 8603877646955073580373639168 + (1187829887820486915333984375 : Int) * 688310211756405886429891133440000) * (688310211756405886429891133440000 : Int) = (-566701640867317166927436657610549 : Int) * 688310211756405886429891133440000 * 8603877646955073580373639168 := rfl
  have hBridge77 : ((q11EdgeS001G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P07AtanValue.hi)) = N3.frac (-566701640867317166927436657610549) (688310211756405886429891133440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1376620423512811772859782266880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-905253231715 : Int) * 1376620423512811772859782266880000 ≤ (-1133403281737263731044413754561259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245652010965992815074982301270016 rfl
  have hInt80 : (-1133403281737263731044413754561259 : Int) * 1099511627776 < ((-905253231715 : Int)+1) * 1376620423512811772859782266880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1130968412546818957784799965609983 rfl
  have hBridge81 : (rdn ((q11EdgeS001G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P07AtanValue.lo))) = N3.frac (-905253231715) 1099511627776 := root129_rdn_cert (-905253231715 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688310211756405886429891133440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-905253231712 : Int)-1) * 688310211756405886429891133440000 < (-566701640867317166927436657610549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191731973940808664817013123710975 rfl
  have hInt84 : (-566701640867317166927436657610549 : Int) * 1099511627776 ≤ (-905253231712 : Int) * 688310211756405886429891133440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 496578237815597221612878009729024 rfl
  have hBridge85 : (rup ((q11EdgeS001G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P07AtanValue.hi))) = N3.frac (-905253231712) 1099511627776 := root129_rup_cert (-905253231712 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G012082P07.g.lo = N3.frac (-905253231715) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-905253231715 : Int) * 1099511627776 = (-905253231715 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P07AtanValue.lo))) = q11EdgeS001G012082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G012082P07.g.hi = N3.frac (-28289163491) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-905253231712 : Int) * 34359738368 = (-28289163491 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P07AtanValue.hi))) = q11EdgeS001G012082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G012082P07.l.lo = N3.frac (543836936895) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (543836936895 : Int) * 2199023255552 = (543836936895 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P07LogValue.lo) = q11EdgeS001G012082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G012082P07.l.hi = N3.frac (271918468449) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (271918468449 : Int) * 1099511627776 = (271918468449 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P07LogValue.hi) = q11EdgeS001G012082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G012082P07.a.lo = N3.frac (1647952520073) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1647952520073 : Int) * 1099511627776 = (1647952520073 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G012082P07AtanValue.lo = q11EdgeS001G012082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G012082P07.a.hi = N3.frac (1647952520075) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1647952520075 : Int) * 1099511627776 = (1647952520075 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G012082P07AtanValue.hi = q11EdgeS001G012082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G012082P07_exact : edge (q11EdgeS001G012082X - pinnedEdge 7) q11EdgeS001G012082Y = q11EdgeS001G012082P07 := by
  rw [q11EdgeS001G012082P07U_exact]
  exact q11EdgeS001G012082P07AtU_exact

end Li2Lean.P0.Q11Data
end
