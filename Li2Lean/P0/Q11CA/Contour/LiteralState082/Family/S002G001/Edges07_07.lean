/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G001.Coordinates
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
def q11EdgeS002G001082P07U : Rat := ((797752620035463670307 : Rat) / 627448541377459480625)
def q11EdgeS002G001082P07LogArgument : Rat := ((644434490171906410771685143091643593474249 : Rat) / 393691672076701481952023695763694750390625)
def q11EdgeS002G001082P07AtanArgument : Rat := ((797752620035463670307 : Rat) / 89583745168750000000)
theorem q11EdgeS002G001082P07U_exact : q11EdgeS002G001082X - pinnedEdge 7 = q11EdgeS002G001082P07U := by
  have hBridge1 : q11EdgeS002G001082X = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (627448541377459480625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029057832680844688081 : Int) * 32 - (36 : Int) * 5019588331019675845000) * (627448541377459480625 : Int) = (797752620035463670307 : Int) * 5019588331019675845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G001082X - pinnedEdge 7) = N3.frac (797752620035463670307) (627448541377459480625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G001082P07U = N3.frac (797752620035463670307) (627448541377459480625) := rfl
  have hInt9 : (627448541377459480625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (627448541377459480625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (797752620035463670307 : Int) * 627448541377459480625 = (797752620035463670307 : Int) * 627448541377459480625 := rfl
  have hBridge12 : (q11EdgeS002G001082X - pinnedEdge 7) = q11EdgeS002G001082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G001082P07LogArgument_exact : q11EdgeS002G001082P07U ^ 2 + q11EdgeS002G001082Y ^ 2 = q11EdgeS002G001082P07LogArgument := by
  have hBridge1 : q11EdgeS002G001082P07U = N3.frac (797752620035463670307) (627448541377459480625) := rfl
  have hInt2 : (627448541377459480625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (627448541377459480625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (393691672076701481952023695763694750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (797752620035463670307 : Int) * (797752620035463670307 : Int) * (393691672076701481952023695763694750390625 : Int) = (636409242773446871805708580591643593474249 : Int) * 627448541377459480625 * 627448541377459480625 := rfl
  have hBridge6 : (q11EdgeS002G001082P07U * q11EdgeS002G001082P07U) = N3.frac (636409242773446871805708580591643593474249) (393691672076701481952023695763694750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P07U ^ 2) = (q11EdgeS002G001082P07U * q11EdgeS002G001082P07U) := pow_two q11EdgeS002G001082P07U
  have hBridge8 : (q11EdgeS002G001082P07U ^ 2) = N3.frac (636409242773446871805708580591643593474249) (393691672076701481952023695763694750390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt10 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143333992270000000 : Int) * (143333992270000000 : Int) * (1007850680516355793797180661155058561 : Int) = (20544633340056419752900000000000000 : Int) * 1003917666203935169 * 1003917666203935169 := rfl
  have hBridge14 : (q11EdgeS002G001082Y * q11EdgeS002G001082Y) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G001082Y ^ 2) = (q11EdgeS002G001082Y * q11EdgeS002G001082Y) := pow_two q11EdgeS002G001082Y
  have hBridge16 : (q11EdgeS002G001082Y ^ 2) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := hBridge15.trans hBridge14
  have hInt17 : (393691672076701481952023695763694750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (393691672076701481952023695763694750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((636409242773446871805708580591643593474249 : Int) * 1007850680516355793797180661155058561 + (20544633340056419752900000000000000 : Int) * 393691672076701481952023695763694750390625) * (393691672076701481952023695763694750390625 : Int) = (644434490171906410771685143091643593474249 : Int) * 393691672076701481952023695763694750390625 * 1007850680516355793797180661155058561 := rfl
  have hBridge21 : ((q11EdgeS002G001082P07U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = N3.frac (644434490171906410771685143091643593474249) (393691672076701481952023695763694750390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G001082P07LogArgument = N3.frac (644434490171906410771685143091643593474249) (393691672076701481952023695763694750390625) := rfl
  have hInt23 : (393691672076701481952023695763694750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (393691672076701481952023695763694750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (644434490171906410771685143091643593474249 : Int) * 393691672076701481952023695763694750390625 = (644434490171906410771685143091643593474249 : Int) * 393691672076701481952023695763694750390625 := rfl
  have hBridge26 : ((q11EdgeS002G001082P07U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = q11EdgeS002G001082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G001082P07AtanArgument_exact : q11EdgeS002G001082P07U / q11EdgeS002G001082Y = q11EdgeS002G001082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G001082P07U = N3.frac (797752620035463670307) (627448541377459480625) := rfl
  have hBridge2 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt3 : (627448541377459480625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89583745168750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (143333992270000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (797752620035463670307 : Int) * 1003917666203935169 * (89583745168750000000 : Int) = (797752620035463670307 : Int) * 627448541377459480625 * (143333992270000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G001082P07U / q11EdgeS002G001082Y) = N3.frac (797752620035463670307) (89583745168750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G001082P07AtanArgument = N3.frac (797752620035463670307) (89583745168750000000) := rfl
  have hInt10 : (89583745168750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (89583745168750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (797752620035463670307 : Int) * 89583745168750000000 = (797752620035463670307 : Int) * 89583745168750000000 := rfl
  have hBridge13 : (q11EdgeS002G001082P07U / q11EdgeS002G001082Y) = q11EdgeS002G001082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G001082P07LogK : Int := 1
def q11EdgeS002G001082P07LogDown : Rat := ((449948059319 : Rat) / 549755813888)
def q11EdgeS002G001082P07LogUp : Rat := ((899896118639 : Rat) / 1099511627776)
def q11EdgeS002G001082P07LogY : Rat := ((-99807754569 : Rat) / 999703873207)
theorem q11EdgeS002G001082P07LogK_exact : logRed q11EdgeS002G001082P07LogArgument = q11EdgeS002G001082P07LogK := by
  have hBridge1 : q11EdgeS002G001082P07LogArgument = N3.frac (644434490171906410771685143091643593474249) (393691672076701481952023695763694750390625) := rfl
  have hInt2 : (393691672076701481952023695763694750390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (125131117810331456884570953767316115338249 : Int) * 644434490171906410771685143091643593474249 + (-204827314952781505334601524851047845078288 : Int) * 393691672076701481952023695763694750390625 = 1 := rfl
  have hBridge4 : q11EdgeS002G001082P07LogArgument.num = (644434490171906410771685143091643593474249 : Int) ∧ q11EdgeS002G001082P07LogArgument.den = (393691672076701481952023695763694750390625 : Nat) := N3.canonical hInt2 (125131117810331456884570953767316115338249) (-204827314952781505334601524851047845078288) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 644434490171906410771685143091643593474249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (644434490171906410771685143091643593474249 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 644434490171906410771685143091643593474249 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 393691672076701481952023695763694750390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (393691672076701481952023695763694750390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 393691672076701481952023695763694750390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (393691672076701481952023695763694750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (393691672076701481952023695763694750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (644434490171906410771685143091643593474249 : Int) * 1 * (393691672076701481952023695763694750390625 : Int) = (644434490171906410771685143091643593474249 : Int) * 393691672076701481952023695763694750390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G001082P07LogArgument / pow2z (0 : Int)) = N3.frac (644434490171906410771685143091643593474249) (393691672076701481952023695763694750390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (393691672076701481952023695763694750390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393691672076701481952023695763694750390624 rfl
  have hInt41 : (4 : Int) * 393691672076701481952023695763694750390625 < (644434490171906410771685143091643593474249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358536782208913304506960646220151778860246 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G001082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G001082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G001082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 644434490171906410771685143091643593474249 : Int) - (Nat.log2 393691672076701481952023695763694750390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G001082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G001082P07LogDown_exact : rdn (q11EdgeS002G001082P07LogArgument / pow2z q11EdgeS002G001082P07LogK) = q11EdgeS002G001082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G001082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G001082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P07LogArgument = N3.frac (644434490171906410771685143091643593474249) (393691672076701481952023695763694750390625) := rfl
  have hInt10 : (393691672076701481952023695763694750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (787383344153402963904047391527389500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (644434490171906410771685143091643593474249 : Int) * 1 * (787383344153402963904047391527389500781250 : Int) = (644434490171906410771685143091643593474249 : Int) * 393691672076701481952023695763694750390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P07LogArgument / pow2z q11EdgeS002G001082P07LogK) = N3.frac (644434490171906410771685143091643593474249) (787383344153402963904047391527389500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (787383344153402963904047391527389500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (899896118638 : Int) * 787383344153402963904047391527389500781250 ≤ (644434490171906410771685143091643593474249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53594495887768876942390382634185443202724 rfl
  have hInt18 : (644434490171906410771685143091643593474249 : Int) * 1099511627776 < ((899896118638 : Int)+1) * 787383344153402963904047391527389500781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733788848265634086961657008893204057578525 rfl
  have hBridge19 : (rdn (q11EdgeS002G001082P07LogArgument / pow2z q11EdgeS002G001082P07LogK)) = N3.frac (899896118638) 1099511627776 := root129_rdn_cert (899896118638 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082P07LogDown = N3.frac (449948059319) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899896118638 : Int) * 549755813888 = (449948059319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G001082P07LogArgument / pow2z q11EdgeS002G001082P07LogK)) = q11EdgeS002G001082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082P07LogUp_exact : rup (q11EdgeS002G001082P07LogArgument / pow2z q11EdgeS002G001082P07LogK) = q11EdgeS002G001082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G001082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G001082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P07LogArgument = N3.frac (644434490171906410771685143091643593474249) (393691672076701481952023695763694750390625) := rfl
  have hInt10 : (393691672076701481952023695763694750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (787383344153402963904047391527389500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (644434490171906410771685143091643593474249 : Int) * 1 * (787383344153402963904047391527389500781250 : Int) = (644434490171906410771685143091643593474249 : Int) * 393691672076701481952023695763694750390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P07LogArgument / pow2z q11EdgeS002G001082P07LogK) = N3.frac (644434490171906410771685143091643593474249) (787383344153402963904047391527389500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (787383344153402963904047391527389500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((899896118639 : Int)-1) * 787383344153402963904047391527389500781250 < (644434490171906410771685143091643593474249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53594495887768876942390382634185443202723 rfl
  have hInt18 : (644434490171906410771685143091643593474249 : Int) * 1099511627776 ≤ (899896118639 : Int) * 787383344153402963904047391527389500781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 733788848265634086961657008893204057578526 rfl
  have hBridge19 : (rup (q11EdgeS002G001082P07LogArgument / pow2z q11EdgeS002G001082P07LogK)) = N3.frac (899896118639) 1099511627776 := root129_rup_cert (899896118639 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082P07LogUp = N3.frac (899896118639) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899896118639 : Int) * 1099511627776 = (899896118639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G001082P07LogArgument / pow2z q11EdgeS002G001082P07LogK)) = q11EdgeS002G001082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082P07LogY_exact : logCoordinate q11EdgeS002G001082P07LogDown = q11EdgeS002G001082P07LogY := by
  have hBridge1 : q11EdgeS002G001082P07LogDown = N3.frac (449948059319) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((449948059319 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-99807754569 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G001082P07LogDown - (1 : Rat)) = N3.frac (-99807754569) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((449948059319 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (999703873207 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G001082P07LogDown + (1 : Rat)) = N3.frac (999703873207) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-99807754569 : Int) * 549755813888 * (999703873207 : Int) = (-99807754569 : Int) * 549755813888 * (999703873207 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G001082P07LogDown - (1 : Rat)) / (q11EdgeS002G001082P07LogDown + (1 : Rat))) = N3.frac (-99807754569) (999703873207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G001082P07LogDown = ((q11EdgeS002G001082P07LogDown - (1 : Rat)) / (q11EdgeS002G001082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G001082P07LogDown = N3.frac (-99807754569) (999703873207) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G001082P07LogY = N3.frac (-99807754569) (999703873207) := rfl
  have hInt23 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-99807754569 : Int) * 999703873207 = (-99807754569 : Int) * 999703873207 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G001082P07LogDown = q11EdgeS002G001082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G001082P07LogH0 : Rat := ((385144490374402058841442788341103129460302563501055979499146407703207686212047153111263451366455879433486743707410932216268 : Rat) / 383861429895783039877708990298300263438197383292017951596571945889371344437162722304713355621609630857159825006930395710865)
def q11EdgeS002G001082P07LogH1 : Rat := ((386402397416526905732204870497267255192679511468386984653230622315714184804516366743141236187596769 : Rat) / 1152266622683159582057043748130706669531022657914229969739442660060924465730534861236735322244569155)
def q11EdgeS002G001082P07LogH2 : Rat := ((77414806371225587758657604529400216923580369764232609088720404427022167648 : Rat) / 384316453324236035641009606049338911679336581230777954329642186585856538865)
def q11EdgeS002G001082P07LogH3 : Rat := ((11072847290194066669166392581140158366757225005975 : Rat) / 76908833453036367417755129877793571458229385645677)
def q11EdgeS002G001082P07LogH4 : Rat := ((11083140466004804520495188 : Rat) / 98941375576402675714020051)
def q11EdgeS002G001082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082P07LogP1 : Rat := ((9961587872105740375761 : Rat) / 999407834105077532464849)
def q11EdgeS002G001082P07LogP2 : Rat := ((99233232933684172473534181768250077476329121 : Rat) / 998816018870602174256560128283033395561420592801)
def q11EdgeS002G001082P07LogP3 : Rat := ((988520569702032192129100950871493323659112977445784915837446836081 : Rat) / 998224554088924767898726249478802367998276834365657024232836848274952049)
def q11EdgeS002G001082P07LogP4 : Rat := ((9847234518470821075354596566266185404659844602868657952833919940755498998074065512632641 : Rat) / 997633439552519118664107141238707073187032604254744562544972000052748455177952260811026253025601)
def q11EdgeS002G001082P07LogP5 : Rat := ((98094091952979941488324141769592269987998467062777905280561924622511377045884839690658190079544658551693814801 : Rat) / 997042675053981921760283091683896788151162034524721952198888171141224271265357720271982741874310729499116428589429599249)
def q11EdgeS002G001082P07LogP6 : Rat := ((977172916724030285532401585613450163442279637159451764739920543345442595801119317659454271081486229931357405254092239492077283438561 : Rat) / 996452260386032689558426669453982786969529147035204273294578460638535873978754035802089430558742572585128386044795729874697392956201733249298401)
theorem q11EdgeS002G001082P07LogH6_exact : hsum (q11EdgeS002G001082P07LogY ^ 2) 6 0 = q11EdgeS002G001082P07LogH6 := by
  have hBridge1 : q11EdgeS002G001082P07LogY = N3.frac (-99807754569) (999703873207) := rfl
  have hInt2 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99807754569 : Int) * (-99807754569 : Int) * (999407834105077532464849 : Int) = (9961587872105740375761 : Int) * 999703873207 * 999703873207 := rfl
  have hBridge6 : (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) = N3.frac (9961587872105740375761) (999407834105077532464849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P07LogY ^ 2) = (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) := pow_two q11EdgeS002G001082P07LogY
  have hBridge8 : (q11EdgeS002G001082P07LogY ^ 2) = N3.frac (9961587872105740375761) (999407834105077532464849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G001082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G001082P07LogH5_exact : hsum (q11EdgeS002G001082P07LogY ^ 2) 5 1 = q11EdgeS002G001082P07LogH5 := by
  have hBridge1 : q11EdgeS002G001082P07LogY = N3.frac (-99807754569) (999703873207) := rfl
  have hInt2 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99807754569 : Int) * (-99807754569 : Int) * (999407834105077532464849 : Int) = (9961587872105740375761 : Int) * 999703873207 * 999703873207 := rfl
  have hBridge6 : (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) = N3.frac (9961587872105740375761) (999407834105077532464849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P07LogY ^ 2) = (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) := pow_two q11EdgeS002G001082P07LogY
  have hBridge8 : (q11EdgeS002G001082P07LogY ^ 2) = N3.frac (9961587872105740375761) (999407834105077532464849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9961587872105740375761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 999407834105077532464849 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G001082P07LogY ^ 2) * q11EdgeS002G001082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082P07LogY ^ 2) * q11EdgeS002G001082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082P07LogY ^ 2) * q11EdgeS002G001082P07LogH6)) = q11EdgeS002G001082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P07LogY ^ 2) 5 0 q11EdgeS002G001082P07LogH6 q11EdgeS002G001082P07LogH5 q11EdgeS002G001082P07LogH6_exact hBridge32
theorem q11EdgeS002G001082P07LogH4_exact : hsum (q11EdgeS002G001082P07LogY ^ 2) 4 2 = q11EdgeS002G001082P07LogH4 := by
  have hBridge1 : q11EdgeS002G001082P07LogY = N3.frac (-99807754569) (999703873207) := rfl
  have hInt2 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99807754569 : Int) * (-99807754569 : Int) * (999407834105077532464849 : Int) = (9961587872105740375761 : Int) * 999703873207 * 999703873207 := rfl
  have hBridge6 : (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) = N3.frac (9961587872105740375761) (999407834105077532464849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P07LogY ^ 2) = (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) := pow_two q11EdgeS002G001082P07LogY
  have hBridge8 : (q11EdgeS002G001082P07LogY ^ 2) = N3.frac (9961587872105740375761) (999407834105077532464849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P07LogH4 = N3.frac (11083140466004804520495188) (98941375576402675714020051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10993486175155852857113339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9961587872105740375761 : Int) * (1 : Int) * (10993486175155852857113339 : Int) = (9961587872105740375761 : Int) * 999407834105077532464849 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G001082P07LogY ^ 2) * q11EdgeS002G001082P07LogH5) = N3.frac (9961587872105740375761) (10993486175155852857113339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10993486175155852857113339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98941375576402675714020051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10993486175155852857113339 + (9961587872105740375761 : Int) * 9) * (98941375576402675714020051 : Int) = (11083140466004804520495188 : Int) * 9 * 10993486175155852857113339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082P07LogY ^ 2) * q11EdgeS002G001082P07LogH5)) = N3.frac (11083140466004804520495188) (98941375576402675714020051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98941375576402675714020051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98941375576402675714020051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11083140466004804520495188 : Int) * 98941375576402675714020051 = (11083140466004804520495188 : Int) * 98941375576402675714020051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082P07LogY ^ 2) * q11EdgeS002G001082P07LogH5)) = q11EdgeS002G001082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P07LogY ^ 2) 4 1 q11EdgeS002G001082P07LogH5 q11EdgeS002G001082P07LogH4 q11EdgeS002G001082P07LogH5_exact hBridge32
theorem q11EdgeS002G001082P07LogH3_exact : hsum (q11EdgeS002G001082P07LogY ^ 2) 3 3 = q11EdgeS002G001082P07LogH3 := by
  have hBridge1 : q11EdgeS002G001082P07LogY = N3.frac (-99807754569) (999703873207) := rfl
  have hInt2 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99807754569 : Int) * (-99807754569 : Int) * (999407834105077532464849 : Int) = (9961587872105740375761 : Int) * 999703873207 * 999703873207 := rfl
  have hBridge6 : (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) = N3.frac (9961587872105740375761) (999407834105077532464849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P07LogY ^ 2) = (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) := pow_two q11EdgeS002G001082P07LogY
  have hBridge8 : (q11EdgeS002G001082P07LogY ^ 2) = N3.frac (9961587872105740375761) (999407834105077532464849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P07LogH3 = N3.frac (11072847290194066669166392581140158366757225005975) (76908833453036367417755129877793571458229385645677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P07LogH4 = N3.frac (11083140466004804520495188) (98941375576402675714020051) := rfl
  have hInt19 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98941375576402675714020051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10986976207576623916822161411113367351175626520811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9961587872105740375761 : Int) * (11083140466004804520495188 : Int) * (10986976207576623916822161411113367351175626520811 : Int) = (12267297516777536049175881432398716511656926452 : Int) * 999407834105077532464849 * 98941375576402675714020051 := rfl
  have hBridge23 : ((q11EdgeS002G001082P07LogY ^ 2) * q11EdgeS002G001082P07LogH4) = N3.frac (12267297516777536049175881432398716511656926452) (10986976207576623916822161411113367351175626520811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10986976207576623916822161411113367351175626520811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76908833453036367417755129877793571458229385645677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10986976207576623916822161411113367351175626520811 + (12267297516777536049175881432398716511656926452 : Int) * 7) * (76908833453036367417755129877793571458229385645677 : Int) = (11072847290194066669166392581140158366757225005975 : Int) * 7 * 10986976207576623916822161411113367351175626520811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082P07LogY ^ 2) * q11EdgeS002G001082P07LogH4)) = N3.frac (11072847290194066669166392581140158366757225005975) (76908833453036367417755129877793571458229385645677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76908833453036367417755129877793571458229385645677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76908833453036367417755129877793571458229385645677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11072847290194066669166392581140158366757225005975 : Int) * 76908833453036367417755129877793571458229385645677 = (11072847290194066669166392581140158366757225005975 : Int) * 76908833453036367417755129877793571458229385645677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082P07LogY ^ 2) * q11EdgeS002G001082P07LogH4)) = q11EdgeS002G001082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P07LogY ^ 2) 3 2 q11EdgeS002G001082P07LogH4 q11EdgeS002G001082P07LogH3 q11EdgeS002G001082P07LogH4_exact hBridge32
theorem q11EdgeS002G001082P07LogH2_exact : hsum (q11EdgeS002G001082P07LogY ^ 2) 2 4 = q11EdgeS002G001082P07LogH2 := by
  have hBridge1 : q11EdgeS002G001082P07LogY = N3.frac (-99807754569) (999703873207) := rfl
  have hInt2 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99807754569 : Int) * (-99807754569 : Int) * (999407834105077532464849 : Int) = (9961587872105740375761 : Int) * 999703873207 * 999703873207 := rfl
  have hBridge6 : (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) = N3.frac (9961587872105740375761) (999407834105077532464849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P07LogY ^ 2) = (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) := pow_two q11EdgeS002G001082P07LogY
  have hBridge8 : (q11EdgeS002G001082P07LogY ^ 2) = N3.frac (9961587872105740375761) (999407834105077532464849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P07LogH2 = N3.frac (77414806371225587758657604529400216923580369764232609088720404427022167648) (384316453324236035641009606049338911679336581230777954329642186585856538865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P07LogH3 = N3.frac (11072847290194066669166392581140158366757225005975) (76908833453036367417755129877793571458229385645677) := rfl
  have hInt19 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76908833453036367417755129877793571458229385645677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76863290664847207128201921209867782335867316246155590865928437317171307773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9961587872105740375761 : Int) * (11072847290194066669166392581140158366757225005975 : Int) * (76863290664847207128201921209867782335867316246155590865928437317171307773 : Int) = (110303141275676126091136663906486917542610703615403644558393421970171975 : Int) * 999407834105077532464849 * 76908833453036367417755129877793571458229385645677 := rfl
  have hBridge23 : ((q11EdgeS002G001082P07LogY ^ 2) * q11EdgeS002G001082P07LogH3) = N3.frac (110303141275676126091136663906486917542610703615403644558393421970171975) (76863290664847207128201921209867782335867316246155590865928437317171307773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76863290664847207128201921209867782335867316246155590865928437317171307773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384316453324236035641009606049338911679336581230777954329642186585856538865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76863290664847207128201921209867782335867316246155590865928437317171307773 + (110303141275676126091136663906486917542610703615403644558393421970171975 : Int) * 5) * (384316453324236035641009606049338911679336581230777954329642186585856538865 : Int) = (77414806371225587758657604529400216923580369764232609088720404427022167648 : Int) * 5 * 76863290664847207128201921209867782335867316246155590865928437317171307773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082P07LogY ^ 2) * q11EdgeS002G001082P07LogH3)) = N3.frac (77414806371225587758657604529400216923580369764232609088720404427022167648) (384316453324236035641009606049338911679336581230777954329642186585856538865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384316453324236035641009606049338911679336581230777954329642186585856538865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384316453324236035641009606049338911679336581230777954329642186585856538865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77414806371225587758657604529400216923580369764232609088720404427022167648 : Int) * 384316453324236035641009606049338911679336581230777954329642186585856538865 = (77414806371225587758657604529400216923580369764232609088720404427022167648 : Int) * 384316453324236035641009606049338911679336581230777954329642186585856538865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082P07LogY ^ 2) * q11EdgeS002G001082P07LogH3)) = q11EdgeS002G001082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P07LogY ^ 2) 2 3 q11EdgeS002G001082P07LogH3 q11EdgeS002G001082P07LogH2 q11EdgeS002G001082P07LogH3_exact hBridge32
theorem q11EdgeS002G001082P07LogH1_exact : hsum (q11EdgeS002G001082P07LogY ^ 2) 1 5 = q11EdgeS002G001082P07LogH1 := by
  have hBridge1 : q11EdgeS002G001082P07LogY = N3.frac (-99807754569) (999703873207) := rfl
  have hInt2 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99807754569 : Int) * (-99807754569 : Int) * (999407834105077532464849 : Int) = (9961587872105740375761 : Int) * 999703873207 * 999703873207 := rfl
  have hBridge6 : (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) = N3.frac (9961587872105740375761) (999407834105077532464849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P07LogY ^ 2) = (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) := pow_two q11EdgeS002G001082P07LogY
  have hBridge8 : (q11EdgeS002G001082P07LogY ^ 2) = N3.frac (9961587872105740375761) (999407834105077532464849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P07LogH1 = N3.frac (386402397416526905732204870497267255192679511468386984653230622315714184804516366743141236187596769) (1152266622683159582057043748130706669531022657914229969739442660060924465730534861236735322244569155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P07LogH2 = N3.frac (77414806371225587758657604529400216923580369764232609088720404427022167648) (384316453324236035641009606049338911679336581230777954329642186585856538865) := rfl
  have hInt19 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384316453324236035641009606049338911679336581230777954329642186585856538865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384088874227719860685681249376902223177007552638076656579814220020308155243511620412245107414856385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9961587872105740375761 : Int) * (77414806371225587758657604529400216923580369764232609088720404427022167648 : Int) * (384088874227719860685681249376902223177007552638076656579814220020308155243511620412245107414856385 : Int) = (771174396269015015507873706788344005223986276770109357805467431802009853668248776965376257580128 : Int) * 999407834105077532464849 * 384316453324236035641009606049338911679336581230777954329642186585856538865 := rfl
  have hBridge23 : ((q11EdgeS002G001082P07LogY ^ 2) * q11EdgeS002G001082P07LogH2) = N3.frac (771174396269015015507873706788344005223986276770109357805467431802009853668248776965376257580128) (384088874227719860685681249376902223177007552638076656579814220020308155243511620412245107414856385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (384088874227719860685681249376902223177007552638076656579814220020308155243511620412245107414856385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1152266622683159582057043748130706669531022657914229969739442660060924465730534861236735322244569155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 384088874227719860685681249376902223177007552638076656579814220020308155243511620412245107414856385 + (771174396269015015507873706788344005223986276770109357805467431802009853668248776965376257580128 : Int) * 3) * (1152266622683159582057043748130706669531022657914229969739442660060924465730534861236735322244569155 : Int) = (386402397416526905732204870497267255192679511468386984653230622315714184804516366743141236187596769 : Int) * 3 * 384088874227719860685681249376902223177007552638076656579814220020308155243511620412245107414856385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082P07LogY ^ 2) * q11EdgeS002G001082P07LogH2)) = N3.frac (386402397416526905732204870497267255192679511468386984653230622315714184804516366743141236187596769) (1152266622683159582057043748130706669531022657914229969739442660060924465730534861236735322244569155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1152266622683159582057043748130706669531022657914229969739442660060924465730534861236735322244569155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1152266622683159582057043748130706669531022657914229969739442660060924465730534861236735322244569155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (386402397416526905732204870497267255192679511468386984653230622315714184804516366743141236187596769 : Int) * 1152266622683159582057043748130706669531022657914229969739442660060924465730534861236735322244569155 = (386402397416526905732204870497267255192679511468386984653230622315714184804516366743141236187596769 : Int) * 1152266622683159582057043748130706669531022657914229969739442660060924465730534861236735322244569155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082P07LogY ^ 2) * q11EdgeS002G001082P07LogH2)) = q11EdgeS002G001082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P07LogY ^ 2) 1 4 q11EdgeS002G001082P07LogH2 q11EdgeS002G001082P07LogH1 q11EdgeS002G001082P07LogH2_exact hBridge32
theorem q11EdgeS002G001082P07LogH0_exact : hsum (q11EdgeS002G001082P07LogY ^ 2) 0 6 = q11EdgeS002G001082P07LogH0 := by
  have hBridge1 : q11EdgeS002G001082P07LogY = N3.frac (-99807754569) (999703873207) := rfl
  have hInt2 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99807754569 : Int) * (-99807754569 : Int) * (999407834105077532464849 : Int) = (9961587872105740375761 : Int) * 999703873207 * 999703873207 := rfl
  have hBridge6 : (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) = N3.frac (9961587872105740375761) (999407834105077532464849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P07LogY ^ 2) = (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) := pow_two q11EdgeS002G001082P07LogY
  have hBridge8 : (q11EdgeS002G001082P07LogY ^ 2) = N3.frac (9961587872105740375761) (999407834105077532464849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P07LogH0 = N3.frac (385144490374402058841442788341103129460302563501055979499146407703207686212047153111263451366455879433486743707410932216268) (383861429895783039877708990298300263438197383292017951596571945889371344437162722304713355621609630857159825006930395710865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P07LogH1 = N3.frac (386402397416526905732204870497267255192679511468386984653230622315714184804516366743141236187596769) (1152266622683159582057043748130706669531022657914229969739442660060924465730534861236735322244569155) := rfl
  have hInt19 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1152266622683159582057043748130706669531022657914229969739442660060924465730534861236735322244569155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (383861429895783039877708990298300263438197383292017951596571945889371344437162722304713355621609630857159825006930395710865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9961587872105740375761 : Int) * (386402397416526905732204870497267255192679511468386984653230622315714184804516366743141236187596769 : Int) * (383861429895783039877708990298300263438197383292017951596571945889371344437162722304713355621609630857159825006930395710865 : Int) = (1283060478619018963733798042802866022105180209038027902574461813836341774884430806550095744846248576326918700480536505403 : Int) * 999407834105077532464849 * 1152266622683159582057043748130706669531022657914229969739442660060924465730534861236735322244569155 := rfl
  have hBridge23 : ((q11EdgeS002G001082P07LogY ^ 2) * q11EdgeS002G001082P07LogH1) = N3.frac (1283060478619018963733798042802866022105180209038027902574461813836341774884430806550095744846248576326918700480536505403) (383861429895783039877708990298300263438197383292017951596571945889371344437162722304713355621609630857159825006930395710865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (383861429895783039877708990298300263438197383292017951596571945889371344437162722304713355621609630857159825006930395710865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (383861429895783039877708990298300263438197383292017951596571945889371344437162722304713355621609630857159825006930395710865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 383861429895783039877708990298300263438197383292017951596571945889371344437162722304713355621609630857159825006930395710865 + (1283060478619018963733798042802866022105180209038027902574461813836341774884430806550095744846248576326918700480536505403 : Int) * 1) * (383861429895783039877708990298300263438197383292017951596571945889371344437162722304713355621609630857159825006930395710865 : Int) = (385144490374402058841442788341103129460302563501055979499146407703207686212047153111263451366455879433486743707410932216268 : Int) * 1 * 383861429895783039877708990298300263438197383292017951596571945889371344437162722304713355621609630857159825006930395710865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082P07LogY ^ 2) * q11EdgeS002G001082P07LogH1)) = N3.frac (385144490374402058841442788341103129460302563501055979499146407703207686212047153111263451366455879433486743707410932216268) (383861429895783039877708990298300263438197383292017951596571945889371344437162722304713355621609630857159825006930395710865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (383861429895783039877708990298300263438197383292017951596571945889371344437162722304713355621609630857159825006930395710865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (383861429895783039877708990298300263438197383292017951596571945889371344437162722304713355621609630857159825006930395710865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (385144490374402058841442788341103129460302563501055979499146407703207686212047153111263451366455879433486743707410932216268 : Int) * 383861429895783039877708990298300263438197383292017951596571945889371344437162722304713355621609630857159825006930395710865 = (385144490374402058841442788341103129460302563501055979499146407703207686212047153111263451366455879433486743707410932216268 : Int) * 383861429895783039877708990298300263438197383292017951596571945889371344437162722304713355621609630857159825006930395710865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082P07LogY ^ 2) * q11EdgeS002G001082P07LogH1)) = q11EdgeS002G001082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P07LogY ^ 2) 0 5 q11EdgeS002G001082P07LogH1 q11EdgeS002G001082P07LogH0 q11EdgeS002G001082P07LogH1_exact hBridge32
theorem q11EdgeS002G001082P07LogP0_exact : (q11EdgeS002G001082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G001082P07LogP0 := by
  have hBridge1 : q11EdgeS002G001082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G001082P07LogP1_exact : (q11EdgeS002G001082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G001082P07LogP1 := by
  have hBridge1 : q11EdgeS002G001082P07LogP1 = N3.frac (9961587872105740375761) (999407834105077532464849) := rfl
  have hBridge2 : q11EdgeS002G001082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082P07LogY = N3.frac (-99807754569) (999703873207) := rfl
  have hInt4 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99807754569 : Int) * (-99807754569 : Int) * (999407834105077532464849 : Int) = (9961587872105740375761 : Int) * 999703873207 * 999703873207 := rfl
  have hBridge8 : (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) = N3.frac (9961587872105740375761) (999407834105077532464849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P07LogY ^ 2) = (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) := pow_two q11EdgeS002G001082P07LogY
  have hBridge10 : (q11EdgeS002G001082P07LogY ^ 2) = N3.frac (9961587872105740375761) (999407834105077532464849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9961587872105740375761 : Int) * (999407834105077532464849 : Int) = (9961587872105740375761 : Int) * 1 * 999407834105077532464849 := rfl
  have hBridge15 : (q11EdgeS002G001082P07LogP0 * (q11EdgeS002G001082P07LogY ^ 2)) = N3.frac (9961587872105740375761) (999407834105077532464849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9961587872105740375761 : Int) * 999407834105077532464849 = (9961587872105740375761 : Int) * 999407834105077532464849 := rfl
  have hBridge19 : (q11EdgeS002G001082P07LogP0 * (q11EdgeS002G001082P07LogY ^ 2)) = q11EdgeS002G001082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P07LogY ^ 2) 0 q11EdgeS002G001082P07LogP0 q11EdgeS002G001082P07LogP1 q11EdgeS002G001082P07LogP0_exact hBridge19
theorem q11EdgeS002G001082P07LogP2_exact : (q11EdgeS002G001082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G001082P07LogP2 := by
  have hBridge1 : q11EdgeS002G001082P07LogP2 = N3.frac (99233232933684172473534181768250077476329121) (998816018870602174256560128283033395561420592801) := rfl
  have hBridge2 : q11EdgeS002G001082P07LogP1 = N3.frac (9961587872105740375761) (999407834105077532464849) := rfl
  have hBridge3 : q11EdgeS002G001082P07LogY = N3.frac (-99807754569) (999703873207) := rfl
  have hInt4 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99807754569 : Int) * (-99807754569 : Int) * (999407834105077532464849 : Int) = (9961587872105740375761 : Int) * 999703873207 * 999703873207 := rfl
  have hBridge8 : (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) = N3.frac (9961587872105740375761) (999407834105077532464849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P07LogY ^ 2) = (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) := pow_two q11EdgeS002G001082P07LogY
  have hBridge10 : (q11EdgeS002G001082P07LogY ^ 2) = N3.frac (9961587872105740375761) (999407834105077532464849) := hBridge9.trans hBridge8
  have hInt11 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998816018870602174256560128283033395561420592801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9961587872105740375761 : Int) * (9961587872105740375761 : Int) * (998816018870602174256560128283033395561420592801 : Int) = (99233232933684172473534181768250077476329121 : Int) * 999407834105077532464849 * 999407834105077532464849 := rfl
  have hBridge15 : (q11EdgeS002G001082P07LogP1 * (q11EdgeS002G001082P07LogY ^ 2)) = N3.frac (99233232933684172473534181768250077476329121) (998816018870602174256560128283033395561420592801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (998816018870602174256560128283033395561420592801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (998816018870602174256560128283033395561420592801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99233232933684172473534181768250077476329121 : Int) * 998816018870602174256560128283033395561420592801 = (99233232933684172473534181768250077476329121 : Int) * 998816018870602174256560128283033395561420592801 := rfl
  have hBridge19 : (q11EdgeS002G001082P07LogP1 * (q11EdgeS002G001082P07LogY ^ 2)) = q11EdgeS002G001082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P07LogY ^ 2) 1 q11EdgeS002G001082P07LogP1 q11EdgeS002G001082P07LogP2 q11EdgeS002G001082P07LogP1_exact hBridge19
theorem q11EdgeS002G001082P07LogP3_exact : (q11EdgeS002G001082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G001082P07LogP3 := by
  have hBridge1 : q11EdgeS002G001082P07LogP3 = N3.frac (988520569702032192129100950871493323659112977445784915837446836081) (998224554088924767898726249478802367998276834365657024232836848274952049) := rfl
  have hBridge2 : q11EdgeS002G001082P07LogP2 = N3.frac (99233232933684172473534181768250077476329121) (998816018870602174256560128283033395561420592801) := rfl
  have hBridge3 : q11EdgeS002G001082P07LogY = N3.frac (-99807754569) (999703873207) := rfl
  have hInt4 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99807754569 : Int) * (-99807754569 : Int) * (999407834105077532464849 : Int) = (9961587872105740375761 : Int) * 999703873207 * 999703873207 := rfl
  have hBridge8 : (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) = N3.frac (9961587872105740375761) (999407834105077532464849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P07LogY ^ 2) = (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) := pow_two q11EdgeS002G001082P07LogY
  have hBridge10 : (q11EdgeS002G001082P07LogY ^ 2) = N3.frac (9961587872105740375761) (999407834105077532464849) := hBridge9.trans hBridge8
  have hInt11 : (998816018870602174256560128283033395561420592801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998224554088924767898726249478802367998276834365657024232836848274952049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99233232933684172473534181768250077476329121 : Int) * (9961587872105740375761 : Int) * (998224554088924767898726249478802367998276834365657024232836848274952049 : Int) = (988520569702032192129100950871493323659112977445784915837446836081 : Int) * 998816018870602174256560128283033395561420592801 * 999407834105077532464849 := rfl
  have hBridge15 : (q11EdgeS002G001082P07LogP2 * (q11EdgeS002G001082P07LogY ^ 2)) = N3.frac (988520569702032192129100950871493323659112977445784915837446836081) (998224554088924767898726249478802367998276834365657024232836848274952049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (998224554088924767898726249478802367998276834365657024232836848274952049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (998224554088924767898726249478802367998276834365657024232836848274952049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (988520569702032192129100950871493323659112977445784915837446836081 : Int) * 998224554088924767898726249478802367998276834365657024232836848274952049 = (988520569702032192129100950871493323659112977445784915837446836081 : Int) * 998224554088924767898726249478802367998276834365657024232836848274952049 := rfl
  have hBridge19 : (q11EdgeS002G001082P07LogP2 * (q11EdgeS002G001082P07LogY ^ 2)) = q11EdgeS002G001082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P07LogY ^ 2) 2 q11EdgeS002G001082P07LogP2 q11EdgeS002G001082P07LogP3 q11EdgeS002G001082P07LogP2_exact hBridge19
theorem q11EdgeS002G001082P07LogP4_exact : (q11EdgeS002G001082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G001082P07LogP4 := by
  have hBridge1 : q11EdgeS002G001082P07LogP4 = N3.frac (9847234518470821075354596566266185404659844602868657952833919940755498998074065512632641) (997633439552519118664107141238707073187032604254744562544972000052748455177952260811026253025601) := rfl
  have hBridge2 : q11EdgeS002G001082P07LogP3 = N3.frac (988520569702032192129100950871493323659112977445784915837446836081) (998224554088924767898726249478802367998276834365657024232836848274952049) := rfl
  have hBridge3 : q11EdgeS002G001082P07LogY = N3.frac (-99807754569) (999703873207) := rfl
  have hInt4 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99807754569 : Int) * (-99807754569 : Int) * (999407834105077532464849 : Int) = (9961587872105740375761 : Int) * 999703873207 * 999703873207 := rfl
  have hBridge8 : (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) = N3.frac (9961587872105740375761) (999407834105077532464849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P07LogY ^ 2) = (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) := pow_two q11EdgeS002G001082P07LogY
  have hBridge10 : (q11EdgeS002G001082P07LogY ^ 2) = N3.frac (9961587872105740375761) (999407834105077532464849) := hBridge9.trans hBridge8
  have hInt11 : (998224554088924767898726249478802367998276834365657024232836848274952049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (997633439552519118664107141238707073187032604254744562544972000052748455177952260811026253025601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (988520569702032192129100950871493323659112977445784915837446836081 : Int) * (9961587872105740375761 : Int) * (997633439552519118664107141238707073187032604254744562544972000052748455177952260811026253025601 : Int) = (9847234518470821075354596566266185404659844602868657952833919940755498998074065512632641 : Int) * 998224554088924767898726249478802367998276834365657024232836848274952049 * 999407834105077532464849 := rfl
  have hBridge15 : (q11EdgeS002G001082P07LogP3 * (q11EdgeS002G001082P07LogY ^ 2)) = N3.frac (9847234518470821075354596566266185404659844602868657952833919940755498998074065512632641) (997633439552519118664107141238707073187032604254744562544972000052748455177952260811026253025601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (997633439552519118664107141238707073187032604254744562544972000052748455177952260811026253025601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (997633439552519118664107141238707073187032604254744562544972000052748455177952260811026253025601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9847234518470821075354596566266185404659844602868657952833919940755498998074065512632641 : Int) * 997633439552519118664107141238707073187032604254744562544972000052748455177952260811026253025601 = (9847234518470821075354596566266185404659844602868657952833919940755498998074065512632641 : Int) * 997633439552519118664107141238707073187032604254744562544972000052748455177952260811026253025601 := rfl
  have hBridge19 : (q11EdgeS002G001082P07LogP3 * (q11EdgeS002G001082P07LogY ^ 2)) = q11EdgeS002G001082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P07LogY ^ 2) 3 q11EdgeS002G001082P07LogP3 q11EdgeS002G001082P07LogP4 q11EdgeS002G001082P07LogP3_exact hBridge19
theorem q11EdgeS002G001082P07LogP5_exact : (q11EdgeS002G001082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G001082P07LogP5 := by
  have hBridge1 : q11EdgeS002G001082P07LogP5 = N3.frac (98094091952979941488324141769592269987998467062777905280561924622511377045884839690658190079544658551693814801) (997042675053981921760283091683896788151162034524721952198888171141224271265357720271982741874310729499116428589429599249) := rfl
  have hBridge2 : q11EdgeS002G001082P07LogP4 = N3.frac (9847234518470821075354596566266185404659844602868657952833919940755498998074065512632641) (997633439552519118664107141238707073187032604254744562544972000052748455177952260811026253025601) := rfl
  have hBridge3 : q11EdgeS002G001082P07LogY = N3.frac (-99807754569) (999703873207) := rfl
  have hInt4 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99807754569 : Int) * (-99807754569 : Int) * (999407834105077532464849 : Int) = (9961587872105740375761 : Int) * 999703873207 * 999703873207 := rfl
  have hBridge8 : (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) = N3.frac (9961587872105740375761) (999407834105077532464849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P07LogY ^ 2) = (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) := pow_two q11EdgeS002G001082P07LogY
  have hBridge10 : (q11EdgeS002G001082P07LogY ^ 2) = N3.frac (9961587872105740375761) (999407834105077532464849) := hBridge9.trans hBridge8
  have hInt11 : (997633439552519118664107141238707073187032604254744562544972000052748455177952260811026253025601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (997042675053981921760283091683896788151162034524721952198888171141224271265357720271982741874310729499116428589429599249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9847234518470821075354596566266185404659844602868657952833919940755498998074065512632641 : Int) * (9961587872105740375761 : Int) * (997042675053981921760283091683896788151162034524721952198888171141224271265357720271982741874310729499116428589429599249 : Int) = (98094091952979941488324141769592269987998467062777905280561924622511377045884839690658190079544658551693814801 : Int) * 997633439552519118664107141238707073187032604254744562544972000052748455177952260811026253025601 * 999407834105077532464849 := rfl
  have hBridge15 : (q11EdgeS002G001082P07LogP4 * (q11EdgeS002G001082P07LogY ^ 2)) = N3.frac (98094091952979941488324141769592269987998467062777905280561924622511377045884839690658190079544658551693814801) (997042675053981921760283091683896788151162034524721952198888171141224271265357720271982741874310729499116428589429599249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (997042675053981921760283091683896788151162034524721952198888171141224271265357720271982741874310729499116428589429599249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (997042675053981921760283091683896788151162034524721952198888171141224271265357720271982741874310729499116428589429599249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98094091952979941488324141769592269987998467062777905280561924622511377045884839690658190079544658551693814801 : Int) * 997042675053981921760283091683896788151162034524721952198888171141224271265357720271982741874310729499116428589429599249 = (98094091952979941488324141769592269987998467062777905280561924622511377045884839690658190079544658551693814801 : Int) * 997042675053981921760283091683896788151162034524721952198888171141224271265357720271982741874310729499116428589429599249 := rfl
  have hBridge19 : (q11EdgeS002G001082P07LogP4 * (q11EdgeS002G001082P07LogY ^ 2)) = q11EdgeS002G001082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P07LogY ^ 2) 4 q11EdgeS002G001082P07LogP4 q11EdgeS002G001082P07LogP5 q11EdgeS002G001082P07LogP4_exact hBridge19
theorem q11EdgeS002G001082P07LogP6_exact : (q11EdgeS002G001082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G001082P07LogP6 := by
  have hBridge1 : q11EdgeS002G001082P07LogP6 = N3.frac (977172916724030285532401585613450163442279637159451764739920543345442595801119317659454271081486229931357405254092239492077283438561) (996452260386032689558426669453982786969529147035204273294578460638535873978754035802089430558742572585128386044795729874697392956201733249298401) := rfl
  have hBridge2 : q11EdgeS002G001082P07LogP5 = N3.frac (98094091952979941488324141769592269987998467062777905280561924622511377045884839690658190079544658551693814801) (997042675053981921760283091683896788151162034524721952198888171141224271265357720271982741874310729499116428589429599249) := rfl
  have hBridge3 : q11EdgeS002G001082P07LogY = N3.frac (-99807754569) (999703873207) := rfl
  have hInt4 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99807754569 : Int) * (-99807754569 : Int) * (999407834105077532464849 : Int) = (9961587872105740375761 : Int) * 999703873207 * 999703873207 := rfl
  have hBridge8 : (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) = N3.frac (9961587872105740375761) (999407834105077532464849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P07LogY ^ 2) = (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) := pow_two q11EdgeS002G001082P07LogY
  have hBridge10 : (q11EdgeS002G001082P07LogY ^ 2) = N3.frac (9961587872105740375761) (999407834105077532464849) := hBridge9.trans hBridge8
  have hInt11 : (997042675053981921760283091683896788151162034524721952198888171141224271265357720271982741874310729499116428589429599249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (996452260386032689558426669453982786969529147035204273294578460638535873978754035802089430558742572585128386044795729874697392956201733249298401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98094091952979941488324141769592269987998467062777905280561924622511377045884839690658190079544658551693814801 : Int) * (9961587872105740375761 : Int) * (996452260386032689558426669453982786969529147035204273294578460638535873978754035802089430558742572585128386044795729874697392956201733249298401 : Int) = (977172916724030285532401585613450163442279637159451764739920543345442595801119317659454271081486229931357405254092239492077283438561 : Int) * 997042675053981921760283091683896788151162034524721952198888171141224271265357720271982741874310729499116428589429599249 * 999407834105077532464849 := rfl
  have hBridge15 : (q11EdgeS002G001082P07LogP5 * (q11EdgeS002G001082P07LogY ^ 2)) = N3.frac (977172916724030285532401585613450163442279637159451764739920543345442595801119317659454271081486229931357405254092239492077283438561) (996452260386032689558426669453982786969529147035204273294578460638535873978754035802089430558742572585128386044795729874697392956201733249298401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (996452260386032689558426669453982786969529147035204273294578460638535873978754035802089430558742572585128386044795729874697392956201733249298401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (996452260386032689558426669453982786969529147035204273294578460638535873978754035802089430558742572585128386044795729874697392956201733249298401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (977172916724030285532401585613450163442279637159451764739920543345442595801119317659454271081486229931357405254092239492077283438561 : Int) * 996452260386032689558426669453982786969529147035204273294578460638535873978754035802089430558742572585128386044795729874697392956201733249298401 = (977172916724030285532401585613450163442279637159451764739920543345442595801119317659454271081486229931357405254092239492077283438561 : Int) * 996452260386032689558426669453982786969529147035204273294578460638535873978754035802089430558742572585128386044795729874697392956201733249298401 := rfl
  have hBridge19 : (q11EdgeS002G001082P07LogP5 * (q11EdgeS002G001082P07LogY ^ 2)) = q11EdgeS002G001082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P07LogY ^ 2) 5 q11EdgeS002G001082P07LogP5 q11EdgeS002G001082P07LogP6 q11EdgeS002G001082P07LogP5_exact hBridge19
def q11EdgeS002G001082P07LogPositive : QI := ⟨((270922484251 : Rat) / 549755813888), ((541844968505 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082P07LogPositive_exact : logPos q11EdgeS002G001082P07LogArgument q11EdgeS002G001082P07LogK = q11EdgeS002G001082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G001082P07LogArgument q11EdgeS002G001082P07LogK q11EdgeS002G001082P07LogDown q11EdgeS002G001082P07LogUp q11EdgeS002G001082P07LogY q11EdgeS002G001082P07LogH0 q11EdgeS002G001082P07LogP6 q11EdgeS002G001082P07LogPositive
    q11EdgeS002G001082P07LogDown_exact q11EdgeS002G001082P07LogUp_exact q11EdgeS002G001082P07LogY_exact q11EdgeS002G001082P07LogH0_exact q11EdgeS002G001082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P07LogDown = N3.frac (449948059319) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G001082P07LogUp = N3.frac (899896118639) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G001082P07LogY = N3.frac (-99807754569) (999703873207) := rfl
  have hBridge7 : q11EdgeS002G001082P07LogH0 = N3.frac (385144490374402058841442788341103129460302563501055979499146407703207686212047153111263451366455879433486743707410932216268) (383861429895783039877708990298300263438197383292017951596571945889371344437162722304713355621609630857159825006930395710865) := rfl
  have hBridge8 : q11EdgeS002G001082P07LogP6 = N3.frac (977172916724030285532401585613450163442279637159451764739920543345442595801119317659454271081486229931357405254092239492077283438561) (996452260386032689558426669453982786969529147035204273294578460638535873978754035802089430558742572585128386044795729874697392956201733249298401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (449948059319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449948059318 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G001082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (999703873207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 999703873206 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-99807754569 : Int) * 1 < (0 : Int) * 999703873207 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99807754568 rfl
  have hBridge16 : q11EdgeS002G001082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G001082P07LogY) = N3.frac (99807754569) (999703873207) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-99807754569) (999703873207))
  have hInt18 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (383861429895783039877708990298300263438197383292017951596571945889371344437162722304713355621609630857159825006930395710865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (383747758241591607321886213222815959667834374747202694538067223809241355368148446917738111286825135075676180426862652210008920592294055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-99807754569 : Int) * (385144490374402058841442788341103129460302563501055979499146407703207686212047153111263451366455879433486743707410932216268 : Int) * (383747758241591607321886213222815959667834374747202694538067223809241355368148446917738111286825135075676180426862652210008920592294055 : Int) = (-38440406768890903608975018304603835799891711686394932574180700205039763739486367548784147303483096093864499675864275469068771773128492 : Int) * 999703873207 * 383861429895783039877708990298300263438197383292017951596571945889371344437162722304713355621609630857159825006930395710865 := rfl
  have hBridge22 : (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogH0) = N3.frac (-38440406768890903608975018304603835799891711686394932574180700205039763739486367548784147303483096093864499675864275469068771773128492) (383747758241591607321886213222815959667834374747202694538067223809241355368148446917738111286825135075676180426862652210008920592294055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (383747758241591607321886213222815959667834374747202694538067223809241355368148446917738111286825135075676180426862652210008920592294055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (383747758241591607321886213222815959667834374747202694538067223809241355368148446917738111286825135075676180426862652210008920592294055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38440406768890903608975018304603835799891711686394932574180700205039763739486367548784147303483096093864499675864275469068771773128492 : Int) * (383747758241591607321886213222815959667834374747202694538067223809241355368148446917738111286825135075676180426862652210008920592294055 : Int) = (-76880813537781807217950036609207671599783423372789865148361400410079527478972735097568294606966192187728999351728550938137543546256984 : Int) * 1 * 383747758241591607321886213222815959667834374747202694538067223809241355368148446917738111286825135075676180426862652210008920592294055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogH0)) = N3.frac (-76880813537781807217950036609207671599783423372789865148361400410079527478972735097568294606966192187728999351728550938137543546256984) (383747758241591607321886213222815959667834374747202694538067223809241355368148446917738111286825135075676180426862652210008920592294055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (996452260386032689558426669453982786969529147035204273294578460638535873978754035802089430558742572585128386044795729874697392956201733249298401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (996157184173786972756074567978231707985746658180172712795027841574700107618177255219331550632972015948996182256343018560869504525380152440570244795011842007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99807754569 : Int) * (977172916724030285532401585613450163442279637159451764739920543345442595801119317659454271081486229931357405254092239492077283438561 : Int) * (996157184173786972756074567978231707985746658180172712795027841574700107618177255219331550632972015948996182256343018560869504525380152440570244795011842007 : Int) = (97529434643865890242940928954053675218159982223476934053755917706783060786396386792439559410579771836742021620621109322112818725416144678535209 : Int) * 999703873207 * 996452260386032689558426669453982786969529147035204273294578460638535873978754035802089430558742572585128386044795729874697392956201733249298401 := rfl
  have hBridge32 : ((-q11EdgeS002G001082P07LogY) * q11EdgeS002G001082P07LogP6) = N3.frac (97529434643865890242940928954053675218159982223476934053755917706783060786396386792439559410579771836742021620621109322112818725416144678535209) (996157184173786972756074567978231707985746658180172712795027841574700107618177255219331550632972015948996182256343018560869504525380152440570244795011842007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (999703873207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-99807754569 : Int) * (-99807754569 : Int) * (999407834105077532464849 : Int) = (9961587872105740375761 : Int) * 999703873207 * 999703873207 := rfl
  have hBridge37 : (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) = N3.frac (9961587872105740375761) (999407834105077532464849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G001082P07LogY ^ 2) = (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogY) := pow_two q11EdgeS002G001082P07LogY
  have hBridge39 : (q11EdgeS002G001082P07LogY ^ 2) = N3.frac (9961587872105740375761) (999407834105077532464849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 999407834105077532464849 - (9961587872105740375761 : Int) * 1) * (999407834105077532464849 : Int) = (989446246232971792089088 : Int) * 1 * 999407834105077532464849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G001082P07LogY ^ 2)) = N3.frac (989446246232971792089088) (999407834105077532464849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (996157184173786972756074567978231707985746658180172712795027841574700107618177255219331550632972015948996182256343018560869504525380152440570244795011842007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (999407834105077532464849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (986227997123274752928467826723734747714108720563600603560308327805030145909812432022935850107426733431857800526028420223844900497829422790455200264994422784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (989446246232971792089088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (97529434643865890242940928954053675218159982223476934053755917706783060786396386792439559410579771836742021620621109322112818725416144678535209 : Int) * 999407834105077532464849 * (986227997123274752928467826723734747714108720563600603560308327805030145909812432022935850107426733431857800526028420223844900497829422790455200264994422784 : Int) = (97529434643865890242940928954053675218159982223476934053755917706783060786396386792439559410579771836742021620621109322112818725416144678535209 : Int) * 996157184173786972756074567978231707985746658180172712795027841574700107618177255219331550632972015948996182256343018560869504525380152440570244795011842007 * (989446246232971792089088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G001082P07LogY) * q11EdgeS002G001082P07LogP6) / ((1 : Rat) - (q11EdgeS002G001082P07LogY ^ 2))) = N3.frac (97529434643865890242940928954053675218159982223476934053755917706783060786396386792439559410579771836742021620621109322112818725416144678535209) (986227997123274752928467826723734747714108720563600603560308327805030145909812432022935850107426733431857800526028420223844900497829422790455200264994422784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (986227997123274752928467826723734747714108720563600603560308327805030145909812432022935850107426733431857800526028420223844900497829422790455200264994422784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (493113998561637376464233913361867373857054360281800301780154163902515072954906216011467925053713366715928900263014210111922450248914711395227600132497211392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (97529434643865890242940928954053675218159982223476934053755917706783060786396386792439559410579771836742021620621109322112818725416144678535209 : Int) * (493113998561637376464233913361867373857054360281800301780154163902515072954906216011467925053713366715928900263014210111922450248914711395227600132497211392 : Int) = (97529434643865890242940928954053675218159982223476934053755917706783060786396386792439559410579771836742021620621109322112818725416144678535209 : Int) * 1 * 986227997123274752928467826723734747714108720563600603560308327805030145909812432022935850107426733431857800526028420223844900497829422790455200264994422784 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G001082P07LogY) * q11EdgeS002G001082P07LogP6) / ((1 : Rat) - (q11EdgeS002G001082P07LogY ^ 2)))) = N3.frac (97529434643865890242940928954053675218159982223476934053755917706783060786396386792439559410579771836742021620621109322112818725416144678535209) (493113998561637376464233913361867373857054360281800301780154163902515072954906216011467925053713366715928900263014210111922450248914711395227600132497211392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G001082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G001082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G001082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G001082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((899896118639 : Int) * 549755813888 - (449948059319 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G001082P07LogUp - q11EdgeS002G001082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (899896118638 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (449948059319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (899896118638 : Int) = (1 : Int) * 1099511627776 * (449948059319 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G001082P07LogUp - q11EdgeS002G001082P07LogDown) / q11EdgeS002G001082P07LogDown) = N3.frac (1) (899896118638) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (383747758241591607321886213222815959667834374747202694538067223809241355368148446917738111286825135075676180426862652210008920592294055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (493113998561637376464233913361867373857054360281800301780154163902515072954906216011467925053713366715928900263014210111922450248914711395227600132497211392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (17258989949657308176248186967665358084996902609863010562305395736588027553421717560401377376879967835057511509205497353917285758712014898832966004637402398720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76880813537781807217950036609207671599783423372789865148361400410079527478972735097568294606966192187728999351728550938137543546256984 : Int) * 493113998561637376464233913361867373857054360281800301780154163902515072954906216011467925053713366715928900263014210111922450248914711395227600132497211392 - (97529434643865890242940928954053675218159982223476934053755917706783060786396386792439559410579771836742021620621109322112818725416144678535209 : Int) * 383747758241591607321886213222815959667834374747202694538067223809241355368148446917738111286825135075676180426862652210008920592294055) * (17258989949657308176248186967665358084996902609863010562305395736588027553421717560401377376879967835057511509205497353917285758712014898832966004637402398720 : Int) = (-3457701471016833949578917705593110202311208718788350809397251930489302086620937384294072882008337555961370263888889509653058584161432038587588925720306468251 : Int) * 383747758241591607321886213222815959667834374747202694538067223809241355368148446917738111286825135075676180426862652210008920592294055 * 493113998561637376464233913361867373857054360281800301780154163902515072954906216011467925053713366715928900263014210111922450248914711395227600132497211392 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P07LogY) * q11EdgeS002G001082P07LogP6) / ((1 : Rat) - (q11EdgeS002G001082P07LogY ^ 2))))) = N3.frac (-3457701471016833949578917705593110202311208718788350809397251930489302086620937384294072882008337555961370263888889509653058584161432038587588925720306468251) (17258989949657308176248186967665358084996902609863010562305395736588027553421717560401377376879967835057511509205497353917285758712014898832966004637402398720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G001082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (17258989949657308176248186967665358084996902609863010562305395736588027553421717560401377376879967835057511509205497353917285758712014898832966004637402398720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1645945544210177247643297859922920044421854268060971313696422170313647036878749614753854501426693709855796004219579444305161071654511918910309410537472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3457701471016833949578917705593110202311208718788350809397251930489302086620937384294072882008337555961370263888889509653058584161432038587588925720306468251 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 17258989949657308176248186967665358084996902609863010562305395736588027553421717560401377376879967835057511509205497353917285758712014898832966004637402398720) * (1645945544210177247643297859922920044421854268060971313696422170313647036878749614753854501426693709855796004219579444305161071654511918910309410537472000000000000000000000 : Int) = (811130404653602757145329547025823493937419942950108372263079233971018410336307641001993813642343615475605620193932621357372365228705487427070001349689009534219374908676949 : Int) * 17258989949657308176248186967665358084996902609863010562305395736588027553421717560401377376879967835057511509205497353917285758712014898832966004637402398720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P07LogY) * q11EdgeS002G001082P07LogP6) / ((1 : Rat) - (q11EdgeS002G001082P07LogY ^ 2))))) + ((q11EdgeS002G001082P07LogK : Rat) * L2.lo)) = N3.frac (811130404653602757145329547025823493937419942950108372263079233971018410336307641001993813642343615475605620193932621357372365228705487427070001349689009534219374908676949) (1645945544210177247643297859922920044421854268060971313696422170313647036878749614753854501426693709855796004219579444305161071654511918910309410537472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (383747758241591607321886213222815959667834374747202694538067223809241355368148446917738111286825135075676180426862652210008920592294055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (493113998561637376464233913361867373857054360281800301780154163902515072954906216011467925053713366715928900263014210111922450248914711395227600132497211392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1568999086332482561477107906151396189545172964533000960209581430598911595765610687309216125170906166823410137200499759447025978064728627166633273148854763520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76880813537781807217950036609207671599783423372789865148361400410079527478972735097568294606966192187728999351728550938137543546256984 : Int) * 493113998561637376464233913361867373857054360281800301780154163902515072954906216011467925053713366715928900263014210111922450248914711395227600132497211392 + (97529434643865890242940928954053675218159982223476934053755917706783060786396386792439559410579771836742021620621109322112818725416144678535209 : Int) * 383747758241591607321886213222815959667834374747202694538067223809241355368148446917738111286825135075676180426862652210008920592294055) * (1568999086332482561477107906151396189545172964533000960209581430598911595765610687309216125170906166823410137200499759447025978064728627166633273148854763520 : Int) = (-314336497364546080832167917570554939753129541956643600967418958645958106580132960912638648630260616982057243623665233467237736955353103752437254144800818511 : Int) * 383747758241591607321886213222815959667834374747202694538067223809241355368148446917738111286825135075676180426862652210008920592294055 * 493113998561637376464233913361867373857054360281800301780154163902515072954906216011467925053713366715928900263014210111922450248914711395227600132497211392 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P07LogY) * q11EdgeS002G001082P07LogP6) / ((1 : Rat) - (q11EdgeS002G001082P07LogY ^ 2))))) = N3.frac (-314336497364546080832167917570554939753129541956643600967418958645958106580132960912638648630260616982057243623665233467237736955353103752437254144800818511) (1568999086332482561477107906151396189545172964533000960209581430598911595765610687309216125170906166823410137200499759447025978064728627166633273148854763520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1568999086332482561477107906151396189545172964533000960209581430598911595765610687309216125170906166823410137200499759447025978064728627166633273148854763520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (899896118638 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (17258989949657308176248186967665358084996902609863010562305395736588027553421717560401377376879967835057511509205497353917285758712014898832966004637402398720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-314336497364546080832167917570554939753129541956643600967418958645958106580132960912638648630260616982057243623665233467237736955353103752437254144800818511 : Int) * 899896118638 + (1 : Int) * 1568999086332482561477107906151396189545172964533000960209581430598911595765610687309216125170906166823410137200499759447025978064728627166633273148854763520) * (17258989949657308176248186967665358084996902609863010562305395736588027553421717560401377376879967835057511509205497353917285758712014898832966004637402398720 : Int) = (-3457701470990828019957501488383763095907549007395949968021287453143077190670216557950275617904970034043127455210766304953932832633965619818631888208486382181 : Int) * 1568999086332482561477107906151396189545172964533000960209581430598911595765610687309216125170906166823410137200499759447025978064728627166633273148854763520 * 899896118638 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P07LogY) * q11EdgeS002G001082P07LogP6) / ((1 : Rat) - (q11EdgeS002G001082P07LogY ^ 2))))) + ((q11EdgeS002G001082P07LogUp - q11EdgeS002G001082P07LogDown) / q11EdgeS002G001082P07LogDown)) = N3.frac (-3457701470990828019957501488383763095907549007395949968021287453143077190670216557950275617904970034043127455210766304953932832633965619818631888208486382181) (17258989949657308176248186967665358084996902609863010562305395736588027553421717560401377376879967835057511509205497353917285758712014898832966004637402398720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G001082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17258989949657308176248186967665358084996902609863010562305395736588027553421717560401377376879967835057511509205497353917285758712014898832966004637402398720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1645945544210177247643297859922920044421854268060971313696422170313647036878749614753854501426693709855796004219579444305161071654511918910309410537472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3457701470990828019957501488383763095907549007395949968021287453143077190670216557950275617904970034043127455210766304953932832633965619818631888208486382181 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 17258989949657308176248186967665358084996902609863010562305395736588027553421717560401377376879967835057511509205497353917285758712014898832966004637402398720) * (1645945544210177247643297859922920044421854268060971313696422170313647036878749614753854501426693709855796004219579444305161071654511918910309410537472000000000000000000000 : Int) = (811130404656082875862396808450746858059801906523570496082522114597323790824991934947343057918084166420758302122090730310293590112421299740423952162079537351834213127808171 : Int) * 17258989949657308176248186967665358084996902609863010562305395736588027553421717560401377376879967835057511509205497353917285758712014898832966004637402398720 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P07LogY) * q11EdgeS002G001082P07LogP6) / ((1 : Rat) - (q11EdgeS002G001082P07LogY ^ 2))))) + ((q11EdgeS002G001082P07LogUp - q11EdgeS002G001082P07LogDown) / q11EdgeS002G001082P07LogDown)) + ((q11EdgeS002G001082P07LogK : Rat) * L2.hi)) = N3.frac (811130404656082875862396808450746858059801906523570496082522114597323790824991934947343057918084166420758302122090730310293590112421299740423952162079537351834213127808171) (1645945544210177247643297859922920044421854268060971313696422170313647036878749614753854501426693709855796004219579444305161071654511918910309410537472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1645945544210177247643297859922920044421854268060971313696422170313647036878749614753854501426693709855796004219579444305161071654511918910309410537472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (541844968502 : Int) * 1645945544210177247643297859922920044421854268060971313696422170313647036878749614753854501426693709855796004219579444305161071654511918910309410537472000000000000000000000 ≤ (811130404653602757145329547025823493937419942950108372263079233971018410336307641001993813642343615475605620193932621357372365228705487427070001349689009534219374908676949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 717593714623122604973309708372202272827445857220585385845050599025800552161930890737456852288847010349390216294487764097577274101058554544377133639784479316603541519335424 rfl
  have hInt115 : (811130404653602757145329547025823493937419942950108372263079233971018410336307641001993813642343615475605620193932621357372365228705487427070001349689009534219374908676949 : Int) * 1099511627776 < ((541844968502 : Int)+1) * 1645945544210177247643297859922920044421854268060971313696422170313647036878749614753854501426693709855796004219579444305161071654511918910309410537472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928351829587054642669988151550717771594408410840385927851371571287846484716818724016397649137846699506405787925091680207583797553453364365932276897687520683396458480664575 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P07LogY) * q11EdgeS002G001082P07LogP6) / ((1 : Rat) - (q11EdgeS002G001082P07LogY ^ 2))))) + ((q11EdgeS002G001082P07LogK : Rat) * L2.lo))) = N3.frac (541844968502) 1099511627776 := root129_rdn_cert (541844968502 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1645945544210177247643297859922920044421854268060971313696422170313647036878749614753854501426693709855796004219579444305161071654511918910309410537472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((541844968505 : Int)-1) * 1645945544210177247643297859922920044421854268060971313696422170313647036878749614753854501426693709855796004219579444305161071654511918910309410537472000000000000000000000 < (811130404656082875862396808450746858059801906523570496082522114597323790824991934947343057918084166420758302122090730310293590112421299740423952162079537351834213127808171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152621993883117511882735290780512627064214837696346753335689524378804862820640419660691206991340194318898872175703797681384242837941356495905143114340095444470427283357695 rfl
  have hInt119 : (811130404656082875862396808450746858059801906523570496082522114597323790824991934947343057918084166420758302122090730310293590112421299740423952162079537351834213127808171 : Int) * 1099511627776 ≤ (541844968505 : Int) * 1645945544210177247643297859922920044421854268060971313696422170313647036878749614753854501426693709855796004219579444305161071654511918910309410537472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1493323550327059735760562569142407417357639430364624560360732645934842174058109195093163294435353515536897132043875646623776828816570562414404267423131904555529572716642304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P07LogY) * q11EdgeS002G001082P07LogP6) / ((1 : Rat) - (q11EdgeS002G001082P07LogY ^ 2))))) + ((q11EdgeS002G001082P07LogUp - q11EdgeS002G001082P07LogDown) / q11EdgeS002G001082P07LogDown)) + ((q11EdgeS002G001082P07LogK : Rat) * L2.hi))) = N3.frac (541844968505) 1099511627776 := root129_rup_cert (541844968505 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G001082P07LogPositive.lo = N3.frac (270922484251) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G001082P07LogPositive.hi = N3.frac (541844968505) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (541844968502 : Int) * 549755813888 = (270922484251 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P07LogY) * q11EdgeS002G001082P07LogP6) / ((1 : Rat) - (q11EdgeS002G001082P07LogY ^ 2))))) + ((q11EdgeS002G001082P07LogK : Rat) * L2.lo))) = q11EdgeS002G001082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (541844968505 : Int) * 1099511627776 = (541844968505 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G001082P07LogY * q11EdgeS002G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P07LogY) * q11EdgeS002G001082P07LogP6) / ((1 : Rat) - (q11EdgeS002G001082P07LogY ^ 2))))) + ((q11EdgeS002G001082P07LogUp - q11EdgeS002G001082P07LogDown) / q11EdgeS002G001082P07LogDown)) + ((q11EdgeS002G001082P07LogK : Rat) * L2.hi))) = q11EdgeS002G001082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G001082P07LogValue : QI := ⟨((270922484251 : Rat) / 549755813888), ((541844968505 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082P07LogValue_exact : logI q11EdgeS002G001082P07LogArgument = q11EdgeS002G001082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G001082P07LogArgument q11EdgeS002G001082P07LogK q11EdgeS002G001082P07LogPositive q11EdgeS002G001082P07LogValue q11EdgeS002G001082P07LogK_exact q11EdgeS002G001082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P07LogArgument = N3.frac (644434490171906410771685143091643593474249) (393691672076701481952023695763694750390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393691672076701481952023695763694750390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393691672076701481952023695763694750390624 rfl
  have hInt7 : (0 : Int) * 393691672076701481952023695763694750390625 < (644434490171906410771685143091643593474249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644434490171906410771685143091643593474248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G001082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082P07LogPositive.lo = N3.frac (270922484251) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G001082P07LogPositive.hi = N3.frac (541844968505) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G001082P07LogValue.lo = N3.frac (270922484251) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G001082P07LogValue.hi = N3.frac (541844968505) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (270922484251 : Int) * 549755813888 = (270922484251 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G001082P07LogPositive.lo = q11EdgeS002G001082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (541844968505 : Int) * 1099511627776 = (541844968505 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G001082P07LogPositive.hi = q11EdgeS002G001082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G001082P07AtanMagnitude : Rat := ((797752620035463670307 : Rat) / 89583745168750000000)
def q11EdgeS002G001082P07AtanReduced : Rat := ((89583745168750000000 : Rat) / 797752620035463670307)
def q11EdgeS002G001082P07AtanRatio : Rat := ((89583745168750000000 : Rat) / 797752620035463670307)
def q11EdgeS002G001082P07AtanDown : Rat := ((61734908165 : Rat) / 549755813888)
def q11EdgeS002G001082P07AtanUp : Rat := ((123469816331 : Rat) / 1099511627776)
def q11EdgeS002G001082P07AtanIndex : Nat := 0
theorem q11EdgeS002G001082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G001082P07AtanArgument = q11EdgeS002G001082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G001082P07AtanArgument = N3.frac (797752620035463670307) (89583745168750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (89583745168750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89583745168749999999 rfl
  have hInt5 : (0 : Int) * 89583745168750000000 ≤ (797752620035463670307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 797752620035463670307 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G001082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G001082P07AtanMagnitude = N3.frac (797752620035463670307) (89583745168750000000) := rfl
  have hInt8 : (89583745168750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89583745168750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (797752620035463670307 : Int) * 89583745168750000000 = (797752620035463670307 : Int) * 89583745168750000000 := rfl
  have hBridge11 : q11EdgeS002G001082P07AtanArgument = q11EdgeS002G001082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G001082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G001082P07AtanMagnitude = q11EdgeS002G001082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G001082P07AtanMagnitude = N3.frac (797752620035463670307) (89583745168750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (89583745168750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89583745168749999999 rfl
  have hInt5 : (1 : Int) * 89583745168750000000 < (797752620035463670307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 708168874866713670306 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G001082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (89583745168750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (797752620035463670307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (797752620035463670307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 89583745168750000000 * (797752620035463670307 : Int) = (89583745168750000000 : Int) * 1 * (797752620035463670307 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G001082P07AtanMagnitude) = N3.frac (89583745168750000000) (797752620035463670307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G001082P07AtanReduced = N3.frac (89583745168750000000) (797752620035463670307) := rfl
  have hInt14 : (797752620035463670307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (797752620035463670307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (89583745168750000000 : Int) * 797752620035463670307 = (89583745168750000000 : Int) * 797752620035463670307 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G001082P07AtanMagnitude) = q11EdgeS002G001082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G001082P07AtanIndex_exact : atIdx q11EdgeS002G001082P07AtanReduced = q11EdgeS002G001082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G001082P07AtanReduced = N3.frac (89583745168750000000) (797752620035463670307) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (797752620035463670307 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 797752620035463670306 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (89583745168750000000 : Int) * 8 < (1 : Int) * 797752620035463670307 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81082658685463670306 rfl
  have hBridge13 : q11EdgeS002G001082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G001082P07AtanIndex]
theorem q11EdgeS002G001082P07AtanRatio_exact : (q11EdgeS002G001082P07AtanReduced - (q11EdgeS002G001082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G001082P07AtanReduced * ((q11EdgeS002G001082P07AtanIndex : Rat) / 4)) = q11EdgeS002G001082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G001082P07AtanReduced = N3.frac (89583745168750000000) (797752620035463670307) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G001082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G001082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G001082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G001082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (797752620035463670307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (797752620035463670307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((89583745168750000000 : Int) * 1 - (0 : Int) * 797752620035463670307) * (797752620035463670307 : Int) = (89583745168750000000 : Int) * 797752620035463670307 * 1 := rfl
  have hBridge16 : (q11EdgeS002G001082P07AtanReduced - ((q11EdgeS002G001082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (89583745168750000000) (797752620035463670307) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (797752620035463670307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (89583745168750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 797752620035463670307 * 1 := rfl
  have hBridge22 : (q11EdgeS002G001082P07AtanReduced * ((q11EdgeS002G001082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G001082P07AtanReduced * ((q11EdgeS002G001082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (797752620035463670307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (797752620035463670307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (89583745168750000000 : Int) * 1 * (797752620035463670307 : Int) = (89583745168750000000 : Int) * 797752620035463670307 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082P07AtanReduced - ((q11EdgeS002G001082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082P07AtanReduced * ((q11EdgeS002G001082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (89583745168750000000) (797752620035463670307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G001082P07AtanRatio = N3.frac (89583745168750000000) (797752620035463670307) := rfl
  have hInt35 : (797752620035463670307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (797752620035463670307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (89583745168750000000 : Int) * 797752620035463670307 = (89583745168750000000 : Int) * 797752620035463670307 := rfl
  have hBridge38 : ((q11EdgeS002G001082P07AtanReduced - ((q11EdgeS002G001082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082P07AtanReduced * ((q11EdgeS002G001082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G001082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G001082P07AtanDown_exact : rdn q11EdgeS002G001082P07AtanRatio = q11EdgeS002G001082P07AtanDown := by
  have hBridge1 : q11EdgeS002G001082P07AtanRatio = N3.frac (89583745168750000000) (797752620035463670307) := rfl
  have hInt2 : 0 < (797752620035463670307 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (123469816330 : Int) * 797752620035463670307 ≤ (89583745168750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207710848007035286690 rfl
  have hInt4 : (89583745168750000000 : Int) * 1099511627776 < ((123469816330 : Int)+1) * 797752620035463670307 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590041772028428383616 rfl
  have hBridge5 : (rdn q11EdgeS002G001082P07AtanRatio) = N3.frac (123469816330) 1099511627776 := root129_rdn_cert (123469816330 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082P07AtanDown = N3.frac (61734908165) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123469816330 : Int) * 549755813888 = (61734908165 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G001082P07AtanRatio) = q11EdgeS002G001082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G001082P07AtanUp_exact : rup q11EdgeS002G001082P07AtanRatio = q11EdgeS002G001082P07AtanUp := by
  have hBridge1 : q11EdgeS002G001082P07AtanRatio = N3.frac (89583745168750000000) (797752620035463670307) := rfl
  have hInt2 : 0 < (797752620035463670307 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((123469816331 : Int)-1) * 797752620035463670307 < (89583745168750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207710848007035286689 rfl
  have hInt4 : (89583745168750000000 : Int) * 1099511627776 ≤ (123469816331 : Int) * 797752620035463670307 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 590041772028428383617 rfl
  have hBridge5 : (rup q11EdgeS002G001082P07AtanRatio) = N3.frac (123469816331) 1099511627776 := root129_rup_cert (123469816331 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082P07AtanUp = N3.frac (123469816331) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123469816331 : Int) * 1099511627776 = (123469816331 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G001082P07AtanRatio) = q11EdgeS002G001082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G001082P07AtanH0 : Rat := ((248609596775118046687482899402391732158249088216363481380995878257480927189984491941133851999476751046365805783156818751 : Rat) / (99 * 2 ^ 390))
def q11EdgeS002G001082P07AtanH1 : Rat := ((273277390226138398612383596459584560239828177653122037865510336673419408532927299294838333885673 : Rat) / (99 * 2 ^ 312))
def q11EdgeS002G001082P07AtanH2 : Rat := ((2708712776115457549782770418582177133369246921082677906567456376475402091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G001082P07AtanH3 : Rat := ((8955262928722804063417914561436281617163578828239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G001082P07AtanH4 : Rat := ((3290245213964961377436959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G001082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082P07AtanP1 : Rat := ((3811198886140983667225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G001082P07AtanP2 : Rat := ((14525236949722274586964105817124209539200625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G001082P07AtanP3 : Rat := ((55358566883715392087707629428748528936973121594669581507512015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G001082P07AtanP4 : Rat := ((210982508445577247637311167682250980299207024685405754153188352194699681598564000390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G001082P07AtanP5 : Rat := ((804096301183014685583253469009884233247036405909826344786250926390248349931565455807758967912686645009765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G001082P07AtanP6 : Rat := ((3064570927418790497159375397600663724847785681980848443571062419525865426884071185262470384410247620633507875936852253750244140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G001082P07AtanH6_exact : hsum (-q11EdgeS002G001082P07AtanDown ^ 2) 6 0 = q11EdgeS002G001082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G001082P07AtanDown = N3.frac (61734908165) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61734908165 : Int) * (61734908165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3811198886140983667225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P07AtanDown ^ 2) = (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) := pow_two q11EdgeS002G001082P07AtanDown
  have hBridge8 : (q11EdgeS002G001082P07AtanDown ^ 2) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P07AtanDown ^ 2)) = N3.frac (-3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G001082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G001082P07AtanH5_exact : hsum (-q11EdgeS002G001082P07AtanDown ^ 2) 5 1 = q11EdgeS002G001082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G001082P07AtanDown = N3.frac (61734908165) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61734908165 : Int) * (61734908165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3811198886140983667225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P07AtanDown ^ 2) = (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) := pow_two q11EdgeS002G001082P07AtanDown
  have hBridge8 : (q11EdgeS002G001082P07AtanDown ^ 2) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P07AtanDown ^ 2)) = N3.frac (-3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3811198886140983667225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P07AtanDown ^ 2)) * q11EdgeS002G001082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082P07AtanDown ^ 2)) * q11EdgeS002G001082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082P07AtanDown ^ 2)) * q11EdgeS002G001082P07AtanH6)) = q11EdgeS002G001082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P07AtanDown ^ 2) 5 0 q11EdgeS002G001082P07AtanH6 q11EdgeS002G001082P07AtanH5 q11EdgeS002G001082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ecead5c7affec6ba : q11EdgeS002G001082P07AtanH4 = N3.frac (3290245213964961377436959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G001082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P07AtanH4_exact : hsum (-q11EdgeS002G001082P07AtanDown ^ 2) 4 2 = q11EdgeS002G001082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G001082P07AtanDown = N3.frac (61734908165) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61734908165 : Int) * (61734908165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3811198886140983667225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P07AtanDown ^ 2) = (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) := pow_two q11EdgeS002G001082P07AtanDown
  have hBridge8 : (q11EdgeS002G001082P07AtanDown ^ 2) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P07AtanDown ^ 2)) = N3.frac (-3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P07AtanH4 = N3.frac (3290245213964961377436959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ecead5c7affec6ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3811198886140983667225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3811198886140983667225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P07AtanDown ^ 2)) * q11EdgeS002G001082P07AtanH5) = N3.frac (-3811198886140983667225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3811198886140983667225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3290245213964961377436959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082P07AtanDown ^ 2)) * q11EdgeS002G001082P07AtanH5)) = N3.frac (3290245213964961377436959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3290245213964961377436959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3290245213964961377436959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082P07AtanDown ^ 2)) * q11EdgeS002G001082P07AtanH5)) = q11EdgeS002G001082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P07AtanDown ^ 2) 4 1 q11EdgeS002G001082P07AtanH5 q11EdgeS002G001082P07AtanH4 q11EdgeS002G001082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0a9f7053add1a595 : q11EdgeS002G001082P07AtanH3 = N3.frac (8955262928722804063417914561436281617163578828239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G001082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P07AtanH3_exact : hsum (-q11EdgeS002G001082P07AtanDown ^ 2) 3 3 = q11EdgeS002G001082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G001082P07AtanDown = N3.frac (61734908165) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61734908165 : Int) * (61734908165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3811198886140983667225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P07AtanDown ^ 2) = (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) := pow_two q11EdgeS002G001082P07AtanDown
  have hBridge8 : (q11EdgeS002G001082P07AtanDown ^ 2) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P07AtanDown ^ 2)) = N3.frac (-3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P07AtanH3 = N3.frac (8955262928722804063417914561436281617163578828239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0a9f7053add1a595
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P07AtanH4 = N3.frac (3290245213964961377436959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ecead5c7affec6ba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3811198886140983667225 : Int) * (3290245213964961377436959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-12539778894593963281055048713674223851071968775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P07AtanDown ^ 2)) * q11EdgeS002G001082P07AtanH4) = N3.frac (-12539778894593963281055048713674223851071968775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-12539778894593963281055048713674223851071968775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8955262928722804063417914561436281617163578828239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082P07AtanDown ^ 2)) * q11EdgeS002G001082P07AtanH4)) = N3.frac (8955262928722804063417914561436281617163578828239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8955262928722804063417914561436281617163578828239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8955262928722804063417914561436281617163578828239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082P07AtanDown ^ 2)) * q11EdgeS002G001082P07AtanH4)) = q11EdgeS002G001082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P07AtanDown ^ 2) 3 2 q11EdgeS002G001082P07AtanH4 q11EdgeS002G001082P07AtanH3 q11EdgeS002G001082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0a6bd0bc024b3e32 : q11EdgeS002G001082P07AtanH2 = N3.frac (2708712776115457549782770418582177133369246921082677906567456376475402091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G001082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P07AtanH2_exact : hsum (-q11EdgeS002G001082P07AtanDown ^ 2) 2 4 = q11EdgeS002G001082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G001082P07AtanDown = N3.frac (61734908165) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61734908165 : Int) * (61734908165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3811198886140983667225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P07AtanDown ^ 2) = (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) := pow_two q11EdgeS002G001082P07AtanDown
  have hBridge8 : (q11EdgeS002G001082P07AtanDown ^ 2) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P07AtanDown ^ 2)) = N3.frac (-3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P07AtanH2 = N3.frac (2708712776115457549782770418582177133369246921082677906567456376475402091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0a6bd0bc024b3e32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P07AtanH3 = N3.frac (8955262928722804063417914561436281617163578828239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0a9f7053add1a595
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3811198886140983667225 : Int) * (8955262928722804063417914561436281617163578828239 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-4875755442721142008278580575904989160278446379359033855380643229823825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P07AtanDown ^ 2)) * q11EdgeS002G001082P07AtanH3) = N3.frac (-4875755442721142008278580575904989160278446379359033855380643229823825) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-4875755442721142008278580575904989160278446379359033855380643229823825 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2708712776115457549782770418582177133369246921082677906567456376475402091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082P07AtanDown ^ 2)) * q11EdgeS002G001082P07AtanH3)) = N3.frac (2708712776115457549782770418582177133369246921082677906567456376475402091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2708712776115457549782770418582177133369246921082677906567456376475402091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2708712776115457549782770418582177133369246921082677906567456376475402091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082P07AtanDown ^ 2)) * q11EdgeS002G001082P07AtanH3)) = q11EdgeS002G001082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P07AtanDown ^ 2) 2 3 q11EdgeS002G001082P07AtanH3 q11EdgeS002G001082P07AtanH2 q11EdgeS002G001082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1db62f78324b6f04 : q11EdgeS002G001082P07AtanH1 = N3.frac (273277390226138398612383596459584560239828177653122037865510336673419408532927299294838333885673) (((99 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G001082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P07AtanH1_exact : hsum (-q11EdgeS002G001082P07AtanDown ^ 2) 1 5 = q11EdgeS002G001082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G001082P07AtanDown = N3.frac (61734908165) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61734908165 : Int) * (61734908165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3811198886140983667225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P07AtanDown ^ 2) = (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) := pow_two q11EdgeS002G001082P07AtanDown
  have hBridge8 : (q11EdgeS002G001082P07AtanDown ^ 2) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P07AtanDown ^ 2)) = N3.frac (-3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P07AtanH1 = N3.frac (273277390226138398612383596459584560239828177653122037865510336673419408532927299294838333885673) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1db62f78324b6f04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P07AtanH2 = N3.frac (2708712776115457549782770418582177133369246921082677906567456376475402091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0a6bd0bc024b3e32
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3811198886140983667225 : Int) * (2708712776115457549782770418582177133369246921082677906567456376475402091 : Int) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (-2064688623041416696349670351334267033176702181915233260475495584913602993483396606559122633495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P07AtanDown ^ 2)) * q11EdgeS002G001082P07AtanH2) = N3.frac (-2064688623041416696349670351334267033176702181915233260475495584913602993483396606559122633495) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 312 : Nat) : Int) + (-2064688623041416696349670351334267033176702181915233260475495584913602993483396606559122633495 : Int) * 3) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (273277390226138398612383596459584560239828177653122037865510336673419408532927299294838333885673 : Int) * 3 * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082P07AtanDown ^ 2)) * q11EdgeS002G001082P07AtanH2)) = N3.frac (273277390226138398612383596459584560239828177653122037865510336673419408532927299294838333885673) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (273277390226138398612383596459584560239828177653122037865510336673419408532927299294838333885673 : Int) * ((99 * 2 ^ 312 : Nat) : Int) = (273277390226138398612383596459584560239828177653122037865510336673419408532927299294838333885673 : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082P07AtanDown ^ 2)) * q11EdgeS002G001082P07AtanH2)) = q11EdgeS002G001082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P07AtanDown ^ 2) 1 4 q11EdgeS002G001082P07AtanH2 q11EdgeS002G001082P07AtanH1 q11EdgeS002G001082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4426c13c1f67f258 : q11EdgeS002G001082P07AtanH0 = N3.frac (248609596775118046687482899402391732158249088216363481380995878257480927189984491941133851999476751046365805783156818751) (((99 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G001082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P07AtanH0_exact : hsum (-q11EdgeS002G001082P07AtanDown ^ 2) 0 6 = q11EdgeS002G001082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G001082P07AtanDown = N3.frac (61734908165) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61734908165 : Int) * (61734908165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3811198886140983667225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P07AtanDown ^ 2) = (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) := pow_two q11EdgeS002G001082P07AtanDown
  have hBridge8 : (q11EdgeS002G001082P07AtanDown ^ 2) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P07AtanDown ^ 2)) = N3.frac (-3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P07AtanH0 = N3.frac (248609596775118046687482899402391732158249088216363481380995878257480927189984491941133851999476751046365805783156818751) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4426c13c1f67f258
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P07AtanH1 = N3.frac (273277390226138398612383596459584560239828177653122037865510336673419408532927299294838333885673) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1db62f78324b6f04
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3811198886140983667225 : Int) * (273277390226138398612383596459584560239828177653122037865510336673419408532927299294838333885673 : Int) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (-1041514485237373601517098672118204910736139801305588707124508751819965954221834492786938991474074453784989163427167425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P07AtanDown ^ 2)) * q11EdgeS002G001082P07AtanH1) = N3.frac (-1041514485237373601517098672118204910736139801305588707124508751819965954221834492786938991474074453784989163427167425) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 390 : Nat) : Int) + (-1041514485237373601517098672118204910736139801305588707124508751819965954221834492786938991474074453784989163427167425 : Int) * 1) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (248609596775118046687482899402391732158249088216363481380995878257480927189984491941133851999476751046365805783156818751 : Int) * 1 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082P07AtanDown ^ 2)) * q11EdgeS002G001082P07AtanH1)) = N3.frac (248609596775118046687482899402391732158249088216363481380995878257480927189984491941133851999476751046365805783156818751) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (248609596775118046687482899402391732158249088216363481380995878257480927189984491941133851999476751046365805783156818751 : Int) * ((99 * 2 ^ 390 : Nat) : Int) = (248609596775118046687482899402391732158249088216363481380995878257480927189984491941133851999476751046365805783156818751 : Int) * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082P07AtanDown ^ 2)) * q11EdgeS002G001082P07AtanH1)) = q11EdgeS002G001082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P07AtanDown ^ 2) 0 5 q11EdgeS002G001082P07AtanH1 q11EdgeS002G001082P07AtanH0 q11EdgeS002G001082P07AtanH1_exact hBridge33
theorem q11EdgeS002G001082P07AtanP0_exact : (q11EdgeS002G001082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G001082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G001082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_46c171091578f5ea : q11EdgeS002G001082P07AtanP1 = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G001082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P07AtanP1_exact : (q11EdgeS002G001082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G001082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G001082P07AtanP1 = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_46c171091578f5ea
  have hBridge2 : q11EdgeS002G001082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082P07AtanDown = N3.frac (61734908165) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61734908165 : Int) * (61734908165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3811198886140983667225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P07AtanDown ^ 2) = (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) := pow_two q11EdgeS002G001082P07AtanDown
  have hBridge10 : (q11EdgeS002G001082P07AtanDown ^ 2) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3811198886140983667225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3811198886140983667225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P07AtanP0 * (q11EdgeS002G001082P07AtanDown ^ 2)) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3811198886140983667225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3811198886140983667225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P07AtanP0 * (q11EdgeS002G001082P07AtanDown ^ 2)) = q11EdgeS002G001082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P07AtanDown ^ 2) 0 q11EdgeS002G001082P07AtanP0 q11EdgeS002G001082P07AtanP1 q11EdgeS002G001082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1ff70f1d99191bcd : q11EdgeS002G001082P07AtanP2 = N3.frac (14525236949722274586964105817124209539200625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G001082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P07AtanP2_exact : (q11EdgeS002G001082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G001082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G001082P07AtanP2 = N3.frac (14525236949722274586964105817124209539200625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ff70f1d99191bcd
  have hBridge2 : q11EdgeS002G001082P07AtanP1 = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_46c171091578f5ea
  have hBridge3 : q11EdgeS002G001082P07AtanDown = N3.frac (61734908165) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61734908165 : Int) * (61734908165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3811198886140983667225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P07AtanDown ^ 2) = (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) := pow_two q11EdgeS002G001082P07AtanDown
  have hBridge10 : (q11EdgeS002G001082P07AtanDown ^ 2) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3811198886140983667225 : Int) * (3811198886140983667225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (14525236949722274586964105817124209539200625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P07AtanP1 * (q11EdgeS002G001082P07AtanDown ^ 2)) = N3.frac (14525236949722274586964105817124209539200625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14525236949722274586964105817124209539200625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (14525236949722274586964105817124209539200625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P07AtanP1 * (q11EdgeS002G001082P07AtanDown ^ 2)) = q11EdgeS002G001082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P07AtanDown ^ 2) 1 q11EdgeS002G001082P07AtanP1 q11EdgeS002G001082P07AtanP2 q11EdgeS002G001082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_68080a340ff5f528 : q11EdgeS002G001082P07AtanP3 = N3.frac (55358566883715392087707629428748528936973121594669581507512015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G001082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P07AtanP3_exact : (q11EdgeS002G001082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G001082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G001082P07AtanP3 = N3.frac (55358566883715392087707629428748528936973121594669581507512015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_68080a340ff5f528
  have hBridge2 : q11EdgeS002G001082P07AtanP2 = N3.frac (14525236949722274586964105817124209539200625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ff70f1d99191bcd
  have hBridge3 : q11EdgeS002G001082P07AtanDown = N3.frac (61734908165) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61734908165 : Int) * (61734908165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3811198886140983667225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P07AtanDown ^ 2) = (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) := pow_two q11EdgeS002G001082P07AtanDown
  have hBridge10 : (q11EdgeS002G001082P07AtanDown ^ 2) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14525236949722274586964105817124209539200625 : Int) * (3811198886140983667225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (55358566883715392087707629428748528936973121594669581507512015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P07AtanP2 * (q11EdgeS002G001082P07AtanDown ^ 2)) = N3.frac (55358566883715392087707629428748528936973121594669581507512015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55358566883715392087707629428748528936973121594669581507512015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (55358566883715392087707629428748528936973121594669581507512015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P07AtanP2 * (q11EdgeS002G001082P07AtanDown ^ 2)) = q11EdgeS002G001082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P07AtanDown ^ 2) 2 q11EdgeS002G001082P07AtanP2 q11EdgeS002G001082P07AtanP3 q11EdgeS002G001082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_82a01d63bd28abed : q11EdgeS002G001082P07AtanP4 = N3.frac (210982508445577247637311167682250980299207024685405754153188352194699681598564000390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G001082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P07AtanP4_exact : (q11EdgeS002G001082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G001082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G001082P07AtanP4 = N3.frac (210982508445577247637311167682250980299207024685405754153188352194699681598564000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_82a01d63bd28abed
  have hBridge2 : q11EdgeS002G001082P07AtanP3 = N3.frac (55358566883715392087707629428748528936973121594669581507512015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_68080a340ff5f528
  have hBridge3 : q11EdgeS002G001082P07AtanDown = N3.frac (61734908165) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61734908165 : Int) * (61734908165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3811198886140983667225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P07AtanDown ^ 2) = (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) := pow_two q11EdgeS002G001082P07AtanDown
  have hBridge10 : (q11EdgeS002G001082P07AtanDown ^ 2) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55358566883715392087707629428748528936973121594669581507512015625 : Int) * (3811198886140983667225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (210982508445577247637311167682250980299207024685405754153188352194699681598564000390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P07AtanP3 * (q11EdgeS002G001082P07AtanDown ^ 2)) = N3.frac (210982508445577247637311167682250980299207024685405754153188352194699681598564000390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (210982508445577247637311167682250980299207024685405754153188352194699681598564000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (210982508445577247637311167682250980299207024685405754153188352194699681598564000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P07AtanP3 * (q11EdgeS002G001082P07AtanDown ^ 2)) = q11EdgeS002G001082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P07AtanDown ^ 2) 3 q11EdgeS002G001082P07AtanP3 q11EdgeS002G001082P07AtanP4 q11EdgeS002G001082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_494648fa2e75469c : q11EdgeS002G001082P07AtanP5 = N3.frac (804096301183014685583253469009884233247036405909826344786250926390248349931565455807758967912686645009765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G001082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P07AtanP5_exact : (q11EdgeS002G001082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G001082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G001082P07AtanP5 = N3.frac (804096301183014685583253469009884233247036405909826344786250926390248349931565455807758967912686645009765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_494648fa2e75469c
  have hBridge2 : q11EdgeS002G001082P07AtanP4 = N3.frac (210982508445577247637311167682250980299207024685405754153188352194699681598564000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_82a01d63bd28abed
  have hBridge3 : q11EdgeS002G001082P07AtanDown = N3.frac (61734908165) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61734908165 : Int) * (61734908165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3811198886140983667225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P07AtanDown ^ 2) = (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) := pow_two q11EdgeS002G001082P07AtanDown
  have hBridge10 : (q11EdgeS002G001082P07AtanDown ^ 2) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (210982508445577247637311167682250980299207024685405754153188352194699681598564000390625 : Int) * (3811198886140983667225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (804096301183014685583253469009884233247036405909826344786250926390248349931565455807758967912686645009765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P07AtanP4 * (q11EdgeS002G001082P07AtanDown ^ 2)) = N3.frac (804096301183014685583253469009884233247036405909826344786250926390248349931565455807758967912686645009765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (804096301183014685583253469009884233247036405909826344786250926390248349931565455807758967912686645009765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (804096301183014685583253469009884233247036405909826344786250926390248349931565455807758967912686645009765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P07AtanP4 * (q11EdgeS002G001082P07AtanDown ^ 2)) = q11EdgeS002G001082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P07AtanDown ^ 2) 4 q11EdgeS002G001082P07AtanP4 q11EdgeS002G001082P07AtanP5 q11EdgeS002G001082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_20d03b8931ba9a22 : q11EdgeS002G001082P07AtanP6 = N3.frac (3064570927418790497159375397600663724847785681980848443571062419525865426884071185262470384410247620633507875936852253750244140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G001082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P07AtanP6_exact : (q11EdgeS002G001082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G001082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G001082P07AtanP6 = N3.frac (3064570927418790497159375397600663724847785681980848443571062419525865426884071185262470384410247620633507875936852253750244140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_20d03b8931ba9a22
  have hBridge2 : q11EdgeS002G001082P07AtanP5 = N3.frac (804096301183014685583253469009884233247036405909826344786250926390248349931565455807758967912686645009765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_494648fa2e75469c
  have hBridge3 : q11EdgeS002G001082P07AtanDown = N3.frac (61734908165) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61734908165 : Int) * (61734908165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3811198886140983667225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P07AtanDown ^ 2) = (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanDown) := pow_two q11EdgeS002G001082P07AtanDown
  have hBridge10 : (q11EdgeS002G001082P07AtanDown ^ 2) = N3.frac (3811198886140983667225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (804096301183014685583253469009884233247036405909826344786250926390248349931565455807758967912686645009765625 : Int) * (3811198886140983667225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3064570927418790497159375397600663724847785681980848443571062419525865426884071185262470384410247620633507875936852253750244140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P07AtanP5 * (q11EdgeS002G001082P07AtanDown ^ 2)) = N3.frac (3064570927418790497159375397600663724847785681980848443571062419525865426884071185262470384410247620633507875936852253750244140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3064570927418790497159375397600663724847785681980848443571062419525865426884071185262470384410247620633507875936852253750244140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3064570927418790497159375397600663724847785681980848443571062419525865426884071185262470384410247620633507875936852253750244140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P07AtanP5 * (q11EdgeS002G001082P07AtanDown ^ 2)) = q11EdgeS002G001082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P07AtanDown ^ 2) 5 q11EdgeS002G001082P07AtanP5 q11EdgeS002G001082P07AtanP6 q11EdgeS002G001082P07AtanP5_exact hBridge19
def q11EdgeS002G001082P07AtanSeries : QI := ⟨((60301999076166704379912071885956198739464028296013953367081200983817547184881745729103186169533439450623864588134649712561015237933406368011900923247953505 : Rat) / (1287 * 2 ^ 507)), ((60301999076694604919590857064671426303024188626742834166105363490060235752535986773355604985901464433102026111474052152808097991204535063712147476371634591 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS002G001082P07AtanShifted : QI := ⟨((60301999076166704379912071885956198739464028296013953367081200983817547184881745729103186169533439450623864588134649712561015237933406368011900923247953505 : Rat) / (1287 * 2 ^ 507)), ((60301999076694604919590857064671426303024188626742834166105363490060235752535986773355604985901464433102026111474052152808097991204535063712147476371634591 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS002G001082P07AtanPositive : QI := ⟨((75029611436966827660096631312790489480873727525702522273152688315224897401040373061783843554222391822663376463142558875756427127555570207026802244076374374985451554590353 : Rat) / (122737884521484375 * 2 ^ 507)), ((75029611437017172178984629088309586017419731288921577226605939794061666521586317130532874840632783374619974118723690160127719727925340006735084583458106930999528325525871 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS002G001082P07AtanValue : QI := ⟨((401038527777 : Rat) / 274877906944), ((802077055555 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5e0de9a7b484e25c : q11EdgeS002G001082P07AtanSeries.lo = N3.frac (60301999076166704379912071885956198739464028296013953367081200983817547184881745729103186169533439450623864588134649712561015237933406368011900923247953505) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7abb1e024df8e3c : q11EdgeS002G001082P07AtanSeries.hi = N3.frac (60301999076694604919590857064671426303024188626742834166105363490060235752535986773355604985901464433102026111474052152808097991204535063712147476371634591) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P07AtanSeries_exact : atser q11EdgeS002G001082P07AtanRatio = q11EdgeS002G001082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G001082P07AtanRatio q11EdgeS002G001082P07AtanDown q11EdgeS002G001082P07AtanUp q11EdgeS002G001082P07AtanH0 q11EdgeS002G001082P07AtanP6 q11EdgeS002G001082P07AtanSeries
    q11EdgeS002G001082P07AtanDown_exact q11EdgeS002G001082P07AtanUp_exact q11EdgeS002G001082P07AtanH0_exact q11EdgeS002G001082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P07AtanDown = N3.frac (61734908165) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G001082P07AtanUp = N3.frac (123469816331) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G001082P07AtanH0 = N3.frac (248609596775118046687482899402391732158249088216363481380995878257480927189984491941133851999476751046365805783156818751) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4426c13c1f67f258
  have hBridge7 : q11EdgeS002G001082P07AtanP6 = N3.frac (3064570927418790497159375397600663724847785681980848443571062419525865426884071185262470384410247620633507875936852253750244140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_20d03b8931ba9a22
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (61734908165 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61734908165 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G001082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (61734908165 : Int) * (248609596775118046687482899402391732158249088216363481380995878257480927189984491941133851999476751046365805783156818751 : Int) * (((99 * 2 ^ 429 : Nat) : Int) : Int) = (15347890625849592769285939249614586966144784708232183173315467920469105264312744117760080939160398853899960677019412109386535001915 : Int) * 549755813888 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanH0) = N3.frac (15347890625849592769285939249614586966144784708232183173315467920469105264312744117760080939160398853899960677019412109386535001915) (((99 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (61734908165 : Int) * (3064570927418790497159375397600663724847785681980848443571062419525865426884071185262470384410247620633507875936852253750244140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (189191004769327911837508733539637336396524877680689573952642723120912004970836656723501310602598884544719367842765787224444598867813720703125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanP6) = N3.frac (189191004769327911837508733539637336396524877680689573952642723120912004970836656723501310602598884544719367842765787224444598867813720703125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (189191004769327911837508733539637336396524877680689573952642723120912004970836656723501310602598884544719367842765787224444598867813720703125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (189191004769327911837508733539637336396524877680689573952642723120912004970836656723501310602598884544719367842765787224444598867813720703125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanP6) / (13 : Rat)) = N3.frac (189191004769327911837508733539637336396524877680689573952642723120912004970836656723501310602598884544719367842765787224444598867813720703125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((15347890625849592769285939249614586966144784708232183173315467920469105264312744117760080939160398853899960677019412109386535001915 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (189191004769327911837508733539637336396524877680689573952642723120912004970836656723501310602598884544719367842765787224444598867813720703125 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (60301999076166704379912071885956198739464028296013953367081200983817547184881745729103186169533439450623864588134649712561015237933406368011900923247953505 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanH0) - ((q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanP6) / (13 : Rat))) = N3.frac (60301999076166704379912071885956198739464028296013953367081200983817547184881745729103186169533439450623864588134649712561015237933406368011900923247953505) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((15347890625849592769285939249614586966144784708232183173315467920469105264312744117760080939160398853899960677019412109386535001915 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (189191004769327911837508733539637336396524877680689573952642723120912004970836656723501310602598884544719367842765787224444598867813720703125 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (60301999076204164198856398812500025468704876488620465292861977519460170444059686306087411827564692710123179167274504147393882863803846398587728039947172255 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanH0) + ((q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanP6) / (13 : Rat))) = N3.frac (60301999076204164198856398812500025468704876488620465292861977519460170444059686306087411827564692710123179167274504147393882863803846398587728039947172255) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((123469816331 : Int) * 549755813888 - (61734908165 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G001082P07AtanUp - q11EdgeS002G001082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((60301999076204164198856398812500025468704876488620465292861977519460170444059686306087411827564692710123179167274504147393882863803846398587728039947172255 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 507 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (60301999076694604919590857064671426303024188626742834166105363490060235752535986773355604985901464433102026111474052152808097991204535063712147476371634591 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanH0) + ((q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G001082P07AtanUp - q11EdgeS002G001082P07AtanDown)) = N3.frac (60301999076694604919590857064671426303024188626742834166105363490060235752535986773355604985901464433102026111474052152808097991204535063712147476371634591) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G001082P07AtanSeries.lo = N3.frac (60301999076166704379912071885956198739464028296013953367081200983817547184881745729103186169533439450623864588134649712561015237933406368011900923247953505) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e0de9a7b484e25c
  have hBridge52 : q11EdgeS002G001082P07AtanSeries.hi = N3.frac (60301999076694604919590857064671426303024188626742834166105363490060235752535986773355604985901464433102026111474052152808097991204535063712147476371634591) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7abb1e024df8e3c
  have hInt53 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (60301999076166704379912071885956198739464028296013953367081200983817547184881745729103186169533439450623864588134649712561015237933406368011900923247953505 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (60301999076166704379912071885956198739464028296013953367081200983817547184881745729103186169533439450623864588134649712561015237933406368011900923247953505 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanH0) - ((q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanP6) / (13 : Rat))) = q11EdgeS002G001082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (60301999076694604919590857064671426303024188626742834166105363490060235752535986773355604985901464433102026111474052152808097991204535063712147476371634591 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (60301999076694604919590857064671426303024188626742834166105363490060235752535986773355604985901464433102026111474052152808097991204535063712147476371634591 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanH0) + ((q11EdgeS002G001082P07AtanDown * q11EdgeS002G001082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G001082P07AtanUp - q11EdgeS002G001082P07AtanDown)) = q11EdgeS002G001082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fae25f8b1af98fd7 : q11EdgeS002G001082P07AtanShifted.lo = N3.frac (60301999076166704379912071885956198739464028296013953367081200983817547184881745729103186169533439450623864588134649712561015237933406368011900923247953505) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a1d97d06eb1e1da : q11EdgeS002G001082P07AtanShifted.hi = N3.frac (60301999076694604919590857064671426303024188626742834166105363490060235752535986773355604985901464433102026111474052152808097991204535063712147476371634591) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P07AtanShifted_exact : atanS q11EdgeS002G001082P07AtanReduced = q11EdgeS002G001082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G001082P07AtanReduced q11EdgeS002G001082P07AtanRatio q11EdgeS002G001082P07AtanIndex q11EdgeS002G001082P07AtanSeries q11EdgeS002G001082P07AtanShifted
    q11EdgeS002G001082P07AtanIndex_exact q11EdgeS002G001082P07AtanRatio_exact q11EdgeS002G001082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P07AtanSeries.lo = N3.frac (60301999076166704379912071885956198739464028296013953367081200983817547184881745729103186169533439450623864588134649712561015237933406368011900923247953505) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e0de9a7b484e25c
  have hBridge5 : q11EdgeS002G001082P07AtanSeries.hi = N3.frac (60301999076694604919590857064671426303024188626742834166105363490060235752535986773355604985901464433102026111474052152808097991204535063712147476371634591) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7abb1e024df8e3c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (60301999076166704379912071885956198739464028296013953367081200983817547184881745729103186169533439450623864588134649712561015237933406368011900923247953505 : Int) * 1) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (60301999076166704379912071885956198739464028296013953367081200983817547184881745729103186169533439450623864588134649712561015237933406368011900923247953505 : Int) * 1 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G001082P07AtanSeries.lo) = N3.frac (60301999076166704379912071885956198739464028296013953367081200983817547184881745729103186169533439450623864588134649712561015237933406368011900923247953505) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (60301999076694604919590857064671426303024188626742834166105363490060235752535986773355604985901464433102026111474052152808097991204535063712147476371634591 : Int) * 1) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (60301999076694604919590857064671426303024188626742834166105363490060235752535986773355604985901464433102026111474052152808097991204535063712147476371634591 : Int) * 1 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G001082P07AtanSeries.hi) = N3.frac (60301999076694604919590857064671426303024188626742834166105363490060235752535986773355604985901464433102026111474052152808097991204535063712147476371634591) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G001082P07AtanShifted.lo = N3.frac (60301999076166704379912071885956198739464028296013953367081200983817547184881745729103186169533439450623864588134649712561015237933406368011900923247953505) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fae25f8b1af98fd7
  have hBridge17 : q11EdgeS002G001082P07AtanShifted.hi = N3.frac (60301999076694604919590857064671426303024188626742834166105363490060235752535986773355604985901464433102026111474052152808097991204535063712147476371634591) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a1d97d06eb1e1da
  have hInt18 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (60301999076166704379912071885956198739464028296013953367081200983817547184881745729103186169533439450623864588134649712561015237933406368011900923247953505 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (60301999076166704379912071885956198739464028296013953367081200983817547184881745729103186169533439450623864588134649712561015237933406368011900923247953505 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G001082P07AtanSeries.lo) = q11EdgeS002G001082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (60301999076694604919590857064671426303024188626742834166105363490060235752535986773355604985901464433102026111474052152808097991204535063712147476371634591 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (60301999076694604919590857064671426303024188626742834166105363490060235752535986773355604985901464433102026111474052152808097991204535063712147476371634591 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G001082P07AtanSeries.hi) = q11EdgeS002G001082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G001082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f8608778bb50da3f : q11EdgeS002G001082P07AtanPositive.lo = N3.frac (75029611436966827660096631312790489480873727525702522273152688315224897401040373061783843554222391822663376463142558875756427127555570207026802244076374374985451554590353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e7541584dae7338 : q11EdgeS002G001082P07AtanPositive.hi = N3.frac (75029611437017172178984629088309586017419731288921577226605939794061666521586317130532874840632783374619974118723690160127719727925340006735084583458106930999528325525871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P07AtanPositive_exact : atanP q11EdgeS002G001082P07AtanMagnitude = q11EdgeS002G001082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G001082P07AtanMagnitude q11EdgeS002G001082P07AtanReduced q11EdgeS002G001082P07AtanShifted q11EdgeS002G001082P07AtanPositive
    q11EdgeS002G001082P07AtanReduced_exact q11EdgeS002G001082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P07AtanMagnitude = N3.frac (797752620035463670307) (89583745168750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (89583745168750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89583745168749999999 rfl
  have hInt7 : (1 : Int) * 89583745168750000000 < (797752620035463670307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 708168874866713670306 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G001082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G001082P07AtanShifted.lo = N3.frac (60301999076166704379912071885956198739464028296013953367081200983817547184881745729103186169533439450623864588134649712561015237933406368011900923247953505) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fae25f8b1af98fd7
  have hBridge24 : q11EdgeS002G001082P07AtanShifted.hi = N3.frac (60301999076694604919590857064671426303024188626742834166105363490060235752535986773355604985901464433102026111474052152808097991204535063712147476371634591) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a1d97d06eb1e1da
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) - (60301999076694604919590857064671426303024188626742834166105363490060235752535986773355604985901464433102026111474052152808097991204535063712147476371634591 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (75029611436966827660096631312790489480873727525702522273152688315224897401040373061783843554222391822663376463142558875756427127555570207026802244076374374985451554590353 : Int) * 100000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082P07AtanShifted.hi) = N3.frac (75029611436966827660096631312790489480873727525702522273152688315224897401040373061783843554222391822663376463142558875756427127555570207026802244076374374985451554590353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) - (60301999076166704379912071885956198739464028296013953367081200983817547184881745729103186169533439450623864588134649712561015237933406368011900923247953505 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (75029611437017172178984629088309586017419731288921577226605939794061666521586317130532874840632783374619974118723690160127719727925340006735084583458106930999528325525871 : Int) * 200000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082P07AtanShifted.lo) = N3.frac (75029611437017172178984629088309586017419731288921577226605939794061666521586317130532874840632783374619974118723690160127719727925340006735084583458106930999528325525871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G001082P07AtanPositive.lo = N3.frac (75029611436966827660096631312790489480873727525702522273152688315224897401040373061783843554222391822663376463142558875756427127555570207026802244076374374985451554590353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f8608778bb50da3f
  have hBridge46 : q11EdgeS002G001082P07AtanPositive.hi = N3.frac (75029611437017172178984629088309586017419731288921577226605939794061666521586317130532874840632783374619974118723690160127719727925340006735084583458106930999528325525871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e7541584dae7338
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (75029611436966827660096631312790489480873727525702522273152688315224897401040373061783843554222391822663376463142558875756427127555570207026802244076374374985451554590353 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (75029611436966827660096631312790489480873727525702522273152688315224897401040373061783843554222391822663376463142558875756427127555570207026802244076374374985451554590353 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082P07AtanShifted.hi) = q11EdgeS002G001082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (75029611437017172178984629088309586017419731288921577226605939794061666521586317130532874840632783374619974118723690160127719727925340006735084583458106930999528325525871 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (75029611437017172178984629088309586017419731288921577226605939794061666521586317130532874840632783374619974118723690160127719727925340006735084583458106930999528325525871 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082P07AtanShifted.lo) = q11EdgeS002G001082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G001082P07AtanValue_exact : atanI q11EdgeS002G001082P07AtanArgument = q11EdgeS002G001082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G001082P07AtanArgument q11EdgeS002G001082P07AtanMagnitude q11EdgeS002G001082P07AtanPositive q11EdgeS002G001082P07AtanValue
    q11EdgeS002G001082P07AtanMagnitude_exact q11EdgeS002G001082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P07AtanArgument = N3.frac (797752620035463670307) (89583745168750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (89583745168750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89583745168749999999 rfl
  have hInt7 : (0 : Int) * 89583745168750000000 ≤ (797752620035463670307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 797752620035463670307 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G001082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082P07AtanPositive.lo = N3.frac (75029611436966827660096631312790489480873727525702522273152688315224897401040373061783843554222391822663376463142558875756427127555570207026802244076374374985451554590353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f8608778bb50da3f
  have hBridge10 : q11EdgeS002G001082P07AtanPositive.hi = N3.frac (75029611437017172178984629088309586017419731288921577226605939794061666521586317130532874840632783374619974118723690160127719727925340006735084583458106930999528325525871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e7541584dae7338
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1604154111108 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (75029611436966827660096631312790489480873727525702522273152688315224897401040373061783843554222391822663376463142558875756427127555570207026802244076374374985451554590353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35393674903398542762601067187581710592023812408915708367866557051663263555587921850521314310511046850991002916016689493883443425225264955764776972839655106028751896444928 rfl
  have hInt13 : (75029611436966827660096631312790489480873727525702522273152688315224897401040373061783843554222391822663376463142558875756427127555570207026802244076374374985451554590353 : Int) * 1099511627776 < ((1604154111108 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16032762015086986860286812937138993862356293954089960382926851038421260321033369069092560308915694485107522016504914649047008346925058541056924870513944893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS002G001082P07AtanPositive.lo) = N3.frac (1604154111108) 1099511627776 := root129_rdn_cert (1604154111108 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1604154111110 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (75029611437017172178984629088309586017419731288921577226605939794061666521586317130532874840632783374619974118723690160127719727925340006735084583458106930999528325525871 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39321621897055024730182063333441476542448495577690485432768379693741668503866472675148322944401871505607547694132561148702443632733946381545107231616703887170034410192895 rfl
  have hInt17 : (75029611437017172178984629088309586017419731288921577226605939794061666521586317130532874840632783374619974118723690160127719727925340006735084583458106930999528325525871 : Int) * 1099511627776 ≤ (1604154111110 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12104815021430504892705816791279227911931610785315183318025028396342855372754818244465551675024869830490977238389042994228008139416377115276594611736896112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS002G001082P07AtanPositive.hi) = N3.frac (1604154111110) 1099511627776 := root129_rup_cert (1604154111110 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G001082P07AtanValue.lo = N3.frac (401038527777) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G001082P07AtanValue.hi = N3.frac (802077055555) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1604154111108 : Int) * 274877906944 = (401038527777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G001082P07AtanPositive.lo) = q11EdgeS002G001082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1604154111110 : Int) * 549755813888 = (802077055555 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G001082P07AtanPositive.hi) = q11EdgeS002G001082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G001082P07 : EV := ⟨⟨((-206113726053 : Rat) / 274877906944), ((-824454904209 : Rat) / 1099511627776)⟩, ⟨((270922484251 : Rat) / 1099511627776), ((541844968505 : Rat) / 2199023255552)⟩, ⟨((401038527777 : Rat) / 274877906944), ((802077055555 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G001082P07AtU_exact : edge q11EdgeS002G001082P07U q11EdgeS002G001082Y = q11EdgeS002G001082P07 := by
  refine q11Edge082_exact q11EdgeS002G001082P07U q11EdgeS002G001082Y q11EdgeS002G001082P07LogArgument q11EdgeS002G001082P07AtanArgument q11EdgeS002G001082P07LogValue q11EdgeS002G001082P07AtanValue q11EdgeS002G001082P07
    q11EdgeS002G001082P07LogArgument_exact q11EdgeS002G001082P07AtanArgument_exact q11EdgeS002G001082P07LogValue_exact q11EdgeS002G001082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P07U = N3.frac (797752620035463670307) (627448541377459480625) := rfl
  have hBridge5 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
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
  have hInt17 : 0 < (627448541377459480625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627448541377459480624 rfl
  have hInt18 : (0 : Int) * 627448541377459480625 ≤ (797752620035463670307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 797752620035463670307 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G001082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003917666203935169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003917666203935168 rfl
  have hInt22 : (0 : Int) * 1003917666203935169 ≤ (143333992270000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143333992270000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G001082P07LogValue.lo = N3.frac (270922484251) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G001082P07LogValue.hi = N3.frac (541844968505) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (270922484251 : Int) * (1099511627776 : Int) = (270922484251 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P07LogValue.lo) = N3.frac (270922484251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (541844968505 : Int) * (2199023255552 : Int) = (541844968505 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P07LogValue.hi) = N3.frac (541844968505) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G001082P07AtanValue.lo = N3.frac (401038527777) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G001082P07AtanValue.hi = N3.frac (802077055555) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((270922484251 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-828589143525 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P07LogValue.lo) - (1 : Rat)) = N3.frac (-828589143525) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (627448541377459480625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27595478683024294511099091353600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (797752620035463670307 : Int) * (-828589143525 : Int) * (27595478683024294511099091353600 : Int) = (-26440366407200383908237204152487 : Int) * 627448541377459480625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P07LogValue.lo) - (1 : Rat))) = N3.frac (-26440366407200383908237204152487) (27595478683024294511099091353600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2155896772111273008679616512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (143333992270000000 : Int) * (401038527777 : Int) * (2155896772111273008679616512 : Int) = (449081665940317955342109375 : Int) * 1003917666203935169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G001082Y * q11EdgeS002G001082P07AtanValue.lo) = N3.frac (449081665940317955342109375) (2155896772111273008679616512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27595478683024294511099091353600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2155896772111273008679616512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27595478683024294511099091353600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-26440366407200383908237204152487 : Int) * 2155896772111273008679616512 + (449081665940317955342109375 : Int) * 27595478683024294511099091353600) * (27595478683024294511099091353600 : Int) = (-20692121083164314079858204152487 : Int) * 27595478683024294511099091353600 * 2155896772111273008679616512 := rfl
  have hBridge57 : ((q11EdgeS002G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P07AtanValue.lo)) = N3.frac (-20692121083164314079858204152487) (27595478683024294511099091353600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((541844968505 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1657178287047 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1657178287047) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (627448541377459480625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1379773934151214725554954567680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (797752620035463670307 : Int) * (-1657178287047 : Int) * (1379773934151214725554954567680000 : Int) = (-1322018320357625937551753816613429 : Int) * 627448541377459480625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1322018320357625937551753816613429) (1379773934151214725554954567680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (143333992270000000 : Int) * (802077055555 : Int) * (4311793544222546017359233024 : Int) = (898163331881755707498828125 : Int) * 1003917666203935169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G001082Y * q11EdgeS002G001082P07AtanValue.hi) = N3.frac (898163331881755707498828125) (4311793544222546017359233024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1379773934151214725554954567680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1379773934151214725554954567680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1322018320357625937551753816613429 : Int) * 4311793544222546017359233024 + (898163331881755707498828125 : Int) * 1379773934151214725554954567680000) * (1379773934151214725554954567680000 : Int) = (-1034606054155464111152128816613429 : Int) * 1379773934151214725554954567680000 * 4311793544222546017359233024 := rfl
  have hBridge77 : ((q11EdgeS002G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P07AtanValue.hi)) = N3.frac (-1034606054155464111152128816613429) (1379773934151214725554954567680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27595478683024294511099091353600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-824454904212 : Int) * 27595478683024294511099091353600 ≤ (-20692121083164314079858204152487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8999398797669029803421532684288 rfl
  have hInt80 : (-20692121083164314079858204152487 : Int) * 1099511627776 < ((-824454904212 : Int)+1) * 27595478683024294511099091353600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18596079885355264707677558669311 rfl
  have hBridge81 : (rdn ((q11EdgeS002G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P07AtanValue.lo))) = N3.frac (-824454904212) 1099511627776 := root129_rdn_cert (-824454904212 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1379773934151214725554954567680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-824454904209 : Int)-1) * 1379773934151214725554954567680000 < (-1034606054155464111152128816613429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 715830394925357265248450401796095 rfl
  have hInt84 : (-1034606054155464111152128816613429 : Int) * 1099511627776 ≤ (-824454904209 : Int) * 1379773934151214725554954567680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 663943539225857460306504165883904 rfl
  have hBridge85 : (rup ((q11EdgeS002G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P07AtanValue.hi))) = N3.frac (-824454904209) 1099511627776 := root129_rup_cert (-824454904209 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G001082P07.g.lo = N3.frac (-206113726053) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-824454904212 : Int) * 274877906944 = (-206113726053 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P07AtanValue.lo))) = q11EdgeS002G001082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G001082P07.g.hi = N3.frac (-824454904209) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-824454904209 : Int) * 1099511627776 = (-824454904209 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P07AtanValue.hi))) = q11EdgeS002G001082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G001082P07.l.lo = N3.frac (270922484251) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (270922484251 : Int) * 1099511627776 = (270922484251 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P07LogValue.lo) = q11EdgeS002G001082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G001082P07.l.hi = N3.frac (541844968505) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (541844968505 : Int) * 2199023255552 = (541844968505 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P07LogValue.hi) = q11EdgeS002G001082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G001082P07.a.lo = N3.frac (401038527777) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (401038527777 : Int) * 274877906944 = (401038527777 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G001082P07AtanValue.lo = q11EdgeS002G001082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G001082P07.a.hi = N3.frac (802077055555) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (802077055555 : Int) * 549755813888 = (802077055555 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G001082P07AtanValue.hi = q11EdgeS002G001082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G001082P07_exact : edge (q11EdgeS002G001082X - pinnedEdge 7) q11EdgeS002G001082Y = q11EdgeS002G001082P07 := by
  rw [q11EdgeS002G001082P07U_exact]
  exact q11EdgeS002G001082P07AtU_exact

end Li2Lean.P0.Q11Data
end
