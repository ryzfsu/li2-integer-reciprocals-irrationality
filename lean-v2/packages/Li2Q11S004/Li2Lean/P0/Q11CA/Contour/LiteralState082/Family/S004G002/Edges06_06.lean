/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G002.Coordinates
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
def q11EdgeS004G002082P06U : Rat := ((264898680197848801761 : Rat) / 214242149019432445000)
def q11EdgeS004G002082P06LogArgument : Rat := ((85108761505123309856185299318263476701121 : Rat) / 45899698416464698554626229918678025000000)
def q11EdgeS004G002082P06AtanArgument : Rat := ((264898680197848801761 : Rat) / 122218864070000000000)
theorem q11EdgeS004G002082P06U_exact : q11EdgeS004G002082X - pinnedEdge 6 = q11EdgeS004G002082P06U := by
  have hBridge1 : q11EdgeS004G002082X = N3.frac (479140829217281246761) (214242149019432445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479140829217281246761 : Int) * 32 - (32 : Int) * 214242149019432445000) * (214242149019432445000 : Int) = (264898680197848801761 : Int) * 214242149019432445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G002082X - pinnedEdge 6) = N3.frac (264898680197848801761) (214242149019432445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G002082P06U = N3.frac (264898680197848801761) (214242149019432445000) := rfl
  have hInt9 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (264898680197848801761 : Int) * 214242149019432445000 = (264898680197848801761 : Int) * 214242149019432445000 := rfl
  have hBridge12 : (q11EdgeS004G002082X - pinnedEdge 6) = q11EdgeS004G002082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G002082P06LogArgument_exact : q11EdgeS004G002082P06U ^ 2 + q11EdgeS004G002082Y ^ 2 = q11EdgeS004G002082P06LogArgument := by
  have hBridge1 : q11EdgeS004G002082P06U = N3.frac (264898680197848801761) (214242149019432445000) := rfl
  have hInt2 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (264898680197848801761 : Int) * (264898680197848801761 : Int) * (45899698416464698554626229918678025000000 : Int) = (70171310770562172891285299318263476701121 : Int) * 214242149019432445000 * 214242149019432445000 := rfl
  have hBridge6 : (q11EdgeS004G002082P06U * q11EdgeS004G002082P06U) = N3.frac (70171310770562172891285299318263476701121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P06U ^ 2) = (q11EdgeS004G002082P06U * q11EdgeS004G002082P06U) := pow_two q11EdgeS004G002082P06U
  have hBridge8 : (q11EdgeS004G002082P06U ^ 2) = N3.frac (70171310770562172891285299318263476701121) (45899698416464698554626229918678025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt10 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24443772814000000 : Int) * (24443772814000000 : Int) * (1835987936658587942185049196747121 : Int) = (597498029382445478596000000000000 : Int) * 42848429803886489 * 42848429803886489 := rfl
  have hBridge14 : (q11EdgeS004G002082Y * q11EdgeS004G002082Y) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G002082Y ^ 2) = (q11EdgeS004G002082Y * q11EdgeS004G002082Y) := pow_two q11EdgeS004G002082Y
  have hBridge16 : (q11EdgeS004G002082Y ^ 2) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := hBridge15.trans hBridge14
  have hInt17 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((70171310770562172891285299318263476701121 : Int) * 1835987936658587942185049196747121 + (597498029382445478596000000000000 : Int) * 45899698416464698554626229918678025000000) * (45899698416464698554626229918678025000000 : Int) = (85108761505123309856185299318263476701121 : Int) * 45899698416464698554626229918678025000000 * 1835987936658587942185049196747121 := rfl
  have hBridge21 : ((q11EdgeS004G002082P06U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = N3.frac (85108761505123309856185299318263476701121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G002082P06LogArgument = N3.frac (85108761505123309856185299318263476701121) (45899698416464698554626229918678025000000) := rfl
  have hInt23 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85108761505123309856185299318263476701121 : Int) * 45899698416464698554626229918678025000000 = (85108761505123309856185299318263476701121 : Int) * 45899698416464698554626229918678025000000 := rfl
  have hBridge26 : ((q11EdgeS004G002082P06U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = q11EdgeS004G002082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G002082P06AtanArgument_exact : q11EdgeS004G002082P06U / q11EdgeS004G002082Y = q11EdgeS004G002082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G002082P06U = N3.frac (264898680197848801761) (214242149019432445000) := rfl
  have hBridge2 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24443772814000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (264898680197848801761 : Int) * 42848429803886489 * (122218864070000000000 : Int) = (264898680197848801761 : Int) * 214242149019432445000 * (24443772814000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G002082P06U / q11EdgeS004G002082Y) = N3.frac (264898680197848801761) (122218864070000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G002082P06AtanArgument = N3.frac (264898680197848801761) (122218864070000000000) := rfl
  have hInt10 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (264898680197848801761 : Int) * 122218864070000000000 = (264898680197848801761 : Int) * 122218864070000000000 := rfl
  have hBridge13 : (q11EdgeS004G002082P06U / q11EdgeS004G002082Y) = q11EdgeS004G002082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G002082P06LogK : Int := 1
def q11EdgeS004G002082P06LogDown : Rat := ((509687841799 : Rat) / 549755813888)
def q11EdgeS004G002082P06LogUp : Rat := ((1019375683599 : Rat) / 1099511627776)
def q11EdgeS004G002082P06LogY : Rat := ((-40067972089 : Rat) / 1059443655687)
theorem q11EdgeS004G002082P06LogK_exact : logRed q11EdgeS004G002082P06LogArgument = q11EdgeS004G002082P06LogK := by
  have hBridge1 : q11EdgeS004G002082P06LogArgument = N3.frac (85108761505123309856185299318263476701121) (45899698416464698554626229918678025000000) := rfl
  have hInt2 : (45899698416464698554626229918678025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (17184981286259588698596328603213052785281 : Int) * 85108761505123309856185299318263476701121 + (-31864969144059287200671053399303070574745 : Int) * 45899698416464698554626229918678025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G002082P06LogArgument.num = (85108761505123309856185299318263476701121 : Int) ∧ q11EdgeS004G002082P06LogArgument.den = (45899698416464698554626229918678025000000 : Nat) := N3.canonical hInt2 (17184981286259588698596328603213052785281) (-31864969144059287200671053399303070574745) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 85108761505123309856185299318263476701121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (85108761505123309856185299318263476701121 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 85108761505123309856185299318263476701121 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45899698416464698554626229918678025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45899698416464698554626229918678025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45899698416464698554626229918678025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85108761505123309856185299318263476701121 : Int) * 1 * (45899698416464698554626229918678025000000 : Int) = (85108761505123309856185299318263476701121 : Int) * 45899698416464698554626229918678025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G002082P06LogArgument / pow2z (0 : Int)) = N3.frac (85108761505123309856185299318263476701121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (45899698416464698554626229918678025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45899698416464698554626229918678024999999 rfl
  have hInt41 : (4 : Int) * 45899698416464698554626229918678025000000 < (85108761505123309856185299318263476701121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71727490849511135350050978280078330103362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G002082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (135 : Int) - 135 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G002082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G002082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 85108761505123309856185299318263476701121 : Int) - (Nat.log2 45899698416464698554626229918678025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G002082P06LogArgument (0) he hBridge42
theorem q11EdgeS004G002082P06LogDown_exact : rdn (q11EdgeS004G002082P06LogArgument / pow2z q11EdgeS004G002082P06LogK) = q11EdgeS004G002082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G002082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G002082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P06LogArgument = N3.frac (85108761505123309856185299318263476701121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (91799396832929397109252459837356050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85108761505123309856185299318263476701121 : Int) * 1 * (91799396832929397109252459837356050000000 : Int) = (85108761505123309856185299318263476701121 : Int) * 45899698416464698554626229918678025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P06LogArgument / pow2z q11EdgeS004G002082P06LogK) = N3.frac (85108761505123309856185299318263476701121) (91799396832929397109252459837356050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (91799396832929397109252459837356050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1019375683598 : Int) * 91799396832929397109252459837356050000000 ≤ (85108761505123309856185299318263476701121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46017808460891577837794987627533453936896 rfl
  have hInt18 : (85108761505123309856185299318263476701121 : Int) * 1099511627776 < ((1019375683598 : Int)+1) * 91799396832929397109252459837356050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45781588372037819271457472209822596063103 rfl
  have hBridge19 : (rdn (q11EdgeS004G002082P06LogArgument / pow2z q11EdgeS004G002082P06LogK)) = N3.frac (1019375683598) 1099511627776 := root129_rdn_cert (1019375683598 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082P06LogDown = N3.frac (509687841799) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1019375683598 : Int) * 549755813888 = (509687841799 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G002082P06LogArgument / pow2z q11EdgeS004G002082P06LogK)) = q11EdgeS004G002082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082P06LogUp_exact : rup (q11EdgeS004G002082P06LogArgument / pow2z q11EdgeS004G002082P06LogK) = q11EdgeS004G002082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G002082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G002082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P06LogArgument = N3.frac (85108761505123309856185299318263476701121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (91799396832929397109252459837356050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85108761505123309856185299318263476701121 : Int) * 1 * (91799396832929397109252459837356050000000 : Int) = (85108761505123309856185299318263476701121 : Int) * 45899698416464698554626229918678025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P06LogArgument / pow2z q11EdgeS004G002082P06LogK) = N3.frac (85108761505123309856185299318263476701121) (91799396832929397109252459837356050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (91799396832929397109252459837356050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1019375683599 : Int)-1) * 91799396832929397109252459837356050000000 < (85108761505123309856185299318263476701121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46017808460891577837794987627533453936895 rfl
  have hInt18 : (85108761505123309856185299318263476701121 : Int) * 1099511627776 ≤ (1019375683599 : Int) * 91799396832929397109252459837356050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45781588372037819271457472209822596063104 rfl
  have hBridge19 : (rup (q11EdgeS004G002082P06LogArgument / pow2z q11EdgeS004G002082P06LogK)) = N3.frac (1019375683599) 1099511627776 := root129_rup_cert (1019375683599 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082P06LogUp = N3.frac (1019375683599) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1019375683599 : Int) * 1099511627776 = (1019375683599 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G002082P06LogArgument / pow2z q11EdgeS004G002082P06LogK)) = q11EdgeS004G002082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082P06LogY_exact : logCoordinate q11EdgeS004G002082P06LogDown = q11EdgeS004G002082P06LogY := by
  have hBridge1 : q11EdgeS004G002082P06LogDown = N3.frac (509687841799) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((509687841799 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-40067972089 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G002082P06LogDown - (1 : Rat)) = N3.frac (-40067972089) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((509687841799 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1059443655687 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G002082P06LogDown + (1 : Rat)) = N3.frac (1059443655687) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-40067972089 : Int) * 549755813888 * (1059443655687 : Int) = (-40067972089 : Int) * 549755813888 * (1059443655687 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G002082P06LogDown - (1 : Rat)) / (q11EdgeS004G002082P06LogDown + (1 : Rat))) = N3.frac (-40067972089) (1059443655687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G002082P06LogDown = ((q11EdgeS004G002082P06LogDown - (1 : Rat)) / (q11EdgeS004G002082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G002082P06LogDown = N3.frac (-40067972089) (1059443655687) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G002082P06LogY = N3.frac (-40067972089) (1059443655687) := rfl
  have hInt23 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-40067972089 : Int) * 1059443655687 = (-40067972089 : Int) * 1059443655687 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G002082P06LogDown = q11EdgeS004G002082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G002082P06LogH0 : Rat := ((686193447829949816974853579051622991917389011902798978584364917650364989553793826651565148939350272773507380193305790211148 : Rat) / 685866159853560522083929835254033757814599680654750143775257193167096569841301627806088794960488667817567727400059895626865)
def q11EdgeS004G002082P06LogH1 : Rat := ((203861551789876676226701066303063049902317676985470621277618404033355375058202202729948319138802123 : Rat) / 611059705459318820757358633675989061600191547838476084266825755713698271066599044958833388477675585)
def q11EdgeS004G002082P06LogH2 : Rat := ((108993823022600352440569412706341374105852075433732961190295997030114294368 : Rat) / 544412285504438536954815175967456622543344584215837721681317498235253640465)
def q11EdgeS004G002082P06LogH3 : Rat := ((13873549445547141409122789244418218198515243645655 : Rat) / 97006801122774427045531390228256892292503099965997)
def q11EdgeS004G002082P06LogH4 : Rat := ((1373453159646189403230772 : Rat) / 12346629455329780681861659)
def q11EdgeS004G002082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082P06LogP1 : Rat := ((1605442387324883023921 : Rat) / 1122420859575434607441969)
def q11EdgeS004G002082P06LogP2 : Rat := ((2577445259019419723944565658086053058214241 : Rat) / 1259828586010057494097810262704634964837702596961)
def q11EdgeS004G002082P06LogP3 : Rat := ((4137939869839338690705518724973720414362047311221559464345858961 : Rat) / 1414057884427113082999519937577809409203492426534643432938487008403256209)
def q11EdgeS004G002082P06LogP4 : Rat := ((6643224063241683631824396194174308074596384947010023360867984839099179550443855206081 : Rat) / 1587168066128100833135996451106465095065432591788249569524222742113502002770387129763203606435521)
def q11EdgeS004G002082P06LogP5 : Rat := ((10665313499624838250025698510971236114976707401941361200557241708938840081010293897511382592431673907663601 : Rat) / 1781470545074183174243973598062425344972986183518831542273395306927523558029354877418412454442827708617059032207947780849)
def q11EdgeS004G002082P06LogP6 : Rat := ((17122546366406003225433740778504861784973413764458224097074536872094670293323395707957068319016185525871831690157132228903999521 : Rat) / 1999559700510482700932460657563533324184812940913760339776753609419089215650558995233128387301490334198913401538963412051832066246280914097051681)
theorem q11EdgeS004G002082P06LogH6_exact : hsum (q11EdgeS004G002082P06LogY ^ 2) 6 0 = q11EdgeS004G002082P06LogH6 := by
  have hBridge1 : q11EdgeS004G002082P06LogY = N3.frac (-40067972089) (1059443655687) := rfl
  have hInt2 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40067972089 : Int) * (-40067972089 : Int) * (1122420859575434607441969 : Int) = (1605442387324883023921 : Int) * 1059443655687 * 1059443655687 := rfl
  have hBridge6 : (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) = N3.frac (1605442387324883023921) (1122420859575434607441969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P06LogY ^ 2) = (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) := pow_two q11EdgeS004G002082P06LogY
  have hBridge8 : (q11EdgeS004G002082P06LogY ^ 2) = N3.frac (1605442387324883023921) (1122420859575434607441969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G002082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G002082P06LogH5_exact : hsum (q11EdgeS004G002082P06LogY ^ 2) 5 1 = q11EdgeS004G002082P06LogH5 := by
  have hBridge1 : q11EdgeS004G002082P06LogY = N3.frac (-40067972089) (1059443655687) := rfl
  have hInt2 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40067972089 : Int) * (-40067972089 : Int) * (1122420859575434607441969 : Int) = (1605442387324883023921 : Int) * 1059443655687 * 1059443655687 := rfl
  have hBridge6 : (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) = N3.frac (1605442387324883023921) (1122420859575434607441969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P06LogY ^ 2) = (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) := pow_two q11EdgeS004G002082P06LogY
  have hBridge8 : (q11EdgeS004G002082P06LogY ^ 2) = N3.frac (1605442387324883023921) (1122420859575434607441969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1605442387324883023921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1122420859575434607441969 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G002082P06LogY ^ 2) * q11EdgeS004G002082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082P06LogY ^ 2) * q11EdgeS004G002082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082P06LogY ^ 2) * q11EdgeS004G002082P06LogH6)) = q11EdgeS004G002082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P06LogY ^ 2) 5 0 q11EdgeS004G002082P06LogH6 q11EdgeS004G002082P06LogH5 q11EdgeS004G002082P06LogH6_exact hBridge32
theorem q11EdgeS004G002082P06LogH4_exact : hsum (q11EdgeS004G002082P06LogY ^ 2) 4 2 = q11EdgeS004G002082P06LogH4 := by
  have hBridge1 : q11EdgeS004G002082P06LogY = N3.frac (-40067972089) (1059443655687) := rfl
  have hInt2 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40067972089 : Int) * (-40067972089 : Int) * (1122420859575434607441969 : Int) = (1605442387324883023921 : Int) * 1059443655687 * 1059443655687 := rfl
  have hBridge6 : (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) = N3.frac (1605442387324883023921) (1122420859575434607441969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P06LogY ^ 2) = (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) := pow_two q11EdgeS004G002082P06LogY
  have hBridge8 : (q11EdgeS004G002082P06LogY ^ 2) = N3.frac (1605442387324883023921) (1122420859575434607441969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P06LogH4 = N3.frac (1373453159646189403230772) (12346629455329780681861659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12346629455329780681861659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1605442387324883023921 : Int) * (1 : Int) * (12346629455329780681861659 : Int) = (1605442387324883023921 : Int) * 1122420859575434607441969 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G002082P06LogY ^ 2) * q11EdgeS004G002082P06LogH5) = N3.frac (1605442387324883023921) (12346629455329780681861659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12346629455329780681861659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12346629455329780681861659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12346629455329780681861659 + (1605442387324883023921 : Int) * 9) * (12346629455329780681861659 : Int) = (1373453159646189403230772 : Int) * 9 * 12346629455329780681861659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082P06LogY ^ 2) * q11EdgeS004G002082P06LogH5)) = N3.frac (1373453159646189403230772) (12346629455329780681861659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12346629455329780681861659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12346629455329780681861659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1373453159646189403230772 : Int) * 12346629455329780681861659 = (1373453159646189403230772 : Int) * 12346629455329780681861659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082P06LogY ^ 2) * q11EdgeS004G002082P06LogH5)) = q11EdgeS004G002082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P06LogY ^ 2) 4 1 q11EdgeS004G002082P06LogH5 q11EdgeS004G002082P06LogH4 q11EdgeS004G002082P06LogH5_exact hBridge32
theorem q11EdgeS004G002082P06LogH3_exact : hsum (q11EdgeS004G002082P06LogY ^ 2) 3 3 = q11EdgeS004G002082P06LogH3 := by
  have hBridge1 : q11EdgeS004G002082P06LogY = N3.frac (-40067972089) (1059443655687) := rfl
  have hInt2 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40067972089 : Int) * (-40067972089 : Int) * (1122420859575434607441969 : Int) = (1605442387324883023921 : Int) * 1059443655687 * 1059443655687 := rfl
  have hBridge6 : (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) = N3.frac (1605442387324883023921) (1122420859575434607441969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P06LogY ^ 2) = (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) := pow_two q11EdgeS004G002082P06LogY
  have hBridge8 : (q11EdgeS004G002082P06LogY ^ 2) = N3.frac (1605442387324883023921) (1122420859575434607441969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P06LogH3 = N3.frac (13873549445547141409122789244418218198515243645655) (97006801122774427045531390228256892292503099965997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P06LogH4 = N3.frac (1373453159646189403230772) (12346629455329780681861659) := rfl
  have hInt19 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12346629455329780681861659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13858114446110632435075912889750984613214728566571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1605442387324883023921 : Int) * (1373453159646189403230772 : Int) * (13858114446110632435075912889750984613214728566571 : Int) = (2204999919501282006696622095319083614359297012 : Int) * 1122420859575434607441969 * 12346629455329780681861659 := rfl
  have hBridge23 : ((q11EdgeS004G002082P06LogY ^ 2) * q11EdgeS004G002082P06LogH4) = N3.frac (2204999919501282006696622095319083614359297012) (13858114446110632435075912889750984613214728566571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13858114446110632435075912889750984613214728566571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (97006801122774427045531390228256892292503099965997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13858114446110632435075912889750984613214728566571 + (2204999919501282006696622095319083614359297012 : Int) * 7) * (97006801122774427045531390228256892292503099965997 : Int) = (13873549445547141409122789244418218198515243645655 : Int) * 7 * 13858114446110632435075912889750984613214728566571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082P06LogY ^ 2) * q11EdgeS004G002082P06LogH4)) = N3.frac (13873549445547141409122789244418218198515243645655) (97006801122774427045531390228256892292503099965997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97006801122774427045531390228256892292503099965997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97006801122774427045531390228256892292503099965997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13873549445547141409122789244418218198515243645655 : Int) * 97006801122774427045531390228256892292503099965997 = (13873549445547141409122789244418218198515243645655 : Int) * 97006801122774427045531390228256892292503099965997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082P06LogY ^ 2) * q11EdgeS004G002082P06LogH4)) = q11EdgeS004G002082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P06LogY ^ 2) 3 2 q11EdgeS004G002082P06LogH4 q11EdgeS004G002082P06LogH3 q11EdgeS004G002082P06LogH4_exact hBridge32
theorem q11EdgeS004G002082P06LogH2_exact : hsum (q11EdgeS004G002082P06LogY ^ 2) 2 4 = q11EdgeS004G002082P06LogH2 := by
  have hBridge1 : q11EdgeS004G002082P06LogY = N3.frac (-40067972089) (1059443655687) := rfl
  have hInt2 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40067972089 : Int) * (-40067972089 : Int) * (1122420859575434607441969 : Int) = (1605442387324883023921 : Int) * 1059443655687 * 1059443655687 := rfl
  have hBridge6 : (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) = N3.frac (1605442387324883023921) (1122420859575434607441969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P06LogY ^ 2) = (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) := pow_two q11EdgeS004G002082P06LogY
  have hBridge8 : (q11EdgeS004G002082P06LogY ^ 2) = N3.frac (1605442387324883023921) (1122420859575434607441969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P06LogH2 = N3.frac (108993823022600352440569412706341374105852075433732961190295997030114294368) (544412285504438536954815175967456622543344584215837721681317498235253640465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P06LogH3 = N3.frac (13873549445547141409122789244418218198515243645655) (97006801122774427045531390228256892292503099965997) := rfl
  have hInt19 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97006801122774427045531390228256892292503099965997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (108882457100887707390963035193491324508668916843167544336263499647050728093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1605442387324883023921 : Int) * (13873549445547141409122789244418218198515243645655 : Int) * (108882457100887707390963035193491324508668916843167544336263499647050728093 : Int) = (22273184342529009921275502570009919436631718113083370806499476612713255 : Int) * 1122420859575434607441969 * 97006801122774427045531390228256892292503099965997 := rfl
  have hBridge23 : ((q11EdgeS004G002082P06LogY ^ 2) * q11EdgeS004G002082P06LogH3) = N3.frac (22273184342529009921275502570009919436631718113083370806499476612713255) (108882457100887707390963035193491324508668916843167544336263499647050728093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (108882457100887707390963035193491324508668916843167544336263499647050728093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (544412285504438536954815175967456622543344584215837721681317498235253640465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 108882457100887707390963035193491324508668916843167544336263499647050728093 + (22273184342529009921275502570009919436631718113083370806499476612713255 : Int) * 5) * (544412285504438536954815175967456622543344584215837721681317498235253640465 : Int) = (108993823022600352440569412706341374105852075433732961190295997030114294368 : Int) * 5 * 108882457100887707390963035193491324508668916843167544336263499647050728093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082P06LogY ^ 2) * q11EdgeS004G002082P06LogH3)) = N3.frac (108993823022600352440569412706341374105852075433732961190295997030114294368) (544412285504438536954815175967456622543344584215837721681317498235253640465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (544412285504438536954815175967456622543344584215837721681317498235253640465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (544412285504438536954815175967456622543344584215837721681317498235253640465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108993823022600352440569412706341374105852075433732961190295997030114294368 : Int) * 544412285504438536954815175967456622543344584215837721681317498235253640465 = (108993823022600352440569412706341374105852075433732961190295997030114294368 : Int) * 544412285504438536954815175967456622543344584215837721681317498235253640465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082P06LogY ^ 2) * q11EdgeS004G002082P06LogH3)) = q11EdgeS004G002082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P06LogY ^ 2) 2 3 q11EdgeS004G002082P06LogH3 q11EdgeS004G002082P06LogH2 q11EdgeS004G002082P06LogH3_exact hBridge32
theorem q11EdgeS004G002082P06LogH1_exact : hsum (q11EdgeS004G002082P06LogY ^ 2) 1 5 = q11EdgeS004G002082P06LogH1 := by
  have hBridge1 : q11EdgeS004G002082P06LogY = N3.frac (-40067972089) (1059443655687) := rfl
  have hInt2 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40067972089 : Int) * (-40067972089 : Int) * (1122420859575434607441969 : Int) = (1605442387324883023921 : Int) * 1059443655687 * 1059443655687 := rfl
  have hBridge6 : (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) = N3.frac (1605442387324883023921) (1122420859575434607441969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P06LogY ^ 2) = (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) := pow_two q11EdgeS004G002082P06LogY
  have hBridge8 : (q11EdgeS004G002082P06LogY ^ 2) = N3.frac (1605442387324883023921) (1122420859575434607441969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P06LogH1 = N3.frac (203861551789876676226701066303063049902317676985470621277618404033355375058202202729948319138802123) (611059705459318820757358633675989061600191547838476084266825755713698271066599044958833388477675585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P06LogH2 = N3.frac (108993823022600352440569412706341374105852075433732961190295997030114294368) (544412285504438536954815175967456622543344584215837721681317498235253640465) := rfl
  have hInt19 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (544412285504438536954815175967456622543344584215837721681317498235253640465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (611059705459318820757358633675989061600191547838476084266825755713698271066599044958833388477675585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1605442387324883023921 : Int) * (108993823022600352440569412706341374105852075433732961190295997030114294368 : Int) * (611059705459318820757358633675989061600191547838476084266825755713698271066599044958833388477675585 : Int) = (174983303437069307581521744400029368920494372645259855343152128789284702669187743670522979576928 : Int) * 1122420859575434607441969 * 544412285504438536954815175967456622543344584215837721681317498235253640465 := rfl
  have hBridge23 : ((q11EdgeS004G002082P06LogY ^ 2) * q11EdgeS004G002082P06LogH2) = N3.frac (174983303437069307581521744400029368920494372645259855343152128789284702669187743670522979576928) (611059705459318820757358633675989061600191547838476084266825755713698271066599044958833388477675585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (611059705459318820757358633675989061600191547838476084266825755713698271066599044958833388477675585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (611059705459318820757358633675989061600191547838476084266825755713698271066599044958833388477675585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 611059705459318820757358633675989061600191547838476084266825755713698271066599044958833388477675585 + (174983303437069307581521744400029368920494372645259855343152128789284702669187743670522979576928 : Int) * 3) * (611059705459318820757358633675989061600191547838476084266825755713698271066599044958833388477675585 : Int) = (203861551789876676226701066303063049902317676985470621277618404033355375058202202729948319138802123 : Int) * 3 * 611059705459318820757358633675989061600191547838476084266825755713698271066599044958833388477675585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082P06LogY ^ 2) * q11EdgeS004G002082P06LogH2)) = N3.frac (203861551789876676226701066303063049902317676985470621277618404033355375058202202729948319138802123) (611059705459318820757358633675989061600191547838476084266825755713698271066599044958833388477675585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (611059705459318820757358633675989061600191547838476084266825755713698271066599044958833388477675585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (611059705459318820757358633675989061600191547838476084266825755713698271066599044958833388477675585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (203861551789876676226701066303063049902317676985470621277618404033355375058202202729948319138802123 : Int) * 611059705459318820757358633675989061600191547838476084266825755713698271066599044958833388477675585 = (203861551789876676226701066303063049902317676985470621277618404033355375058202202729948319138802123 : Int) * 611059705459318820757358633675989061600191547838476084266825755713698271066599044958833388477675585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082P06LogY ^ 2) * q11EdgeS004G002082P06LogH2)) = q11EdgeS004G002082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P06LogY ^ 2) 1 4 q11EdgeS004G002082P06LogH2 q11EdgeS004G002082P06LogH1 q11EdgeS004G002082P06LogH2_exact hBridge32
theorem q11EdgeS004G002082P06LogH0_exact : hsum (q11EdgeS004G002082P06LogY ^ 2) 0 6 = q11EdgeS004G002082P06LogH0 := by
  have hBridge1 : q11EdgeS004G002082P06LogY = N3.frac (-40067972089) (1059443655687) := rfl
  have hInt2 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40067972089 : Int) * (-40067972089 : Int) * (1122420859575434607441969 : Int) = (1605442387324883023921 : Int) * 1059443655687 * 1059443655687 := rfl
  have hBridge6 : (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) = N3.frac (1605442387324883023921) (1122420859575434607441969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P06LogY ^ 2) = (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) := pow_two q11EdgeS004G002082P06LogY
  have hBridge8 : (q11EdgeS004G002082P06LogY ^ 2) = N3.frac (1605442387324883023921) (1122420859575434607441969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P06LogH0 = N3.frac (686193447829949816974853579051622991917389011902798978584364917650364989553793826651565148939350272773507380193305790211148) (685866159853560522083929835254033757814599680654750143775257193167096569841301627806088794960488667817567727400059895626865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P06LogH1 = N3.frac (203861551789876676226701066303063049902317676985470621277618404033355375058202202729948319138802123) (611059705459318820757358633675989061600191547838476084266825755713698271066599044958833388477675585) := rfl
  have hInt19 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (611059705459318820757358633675989061600191547838476084266825755713698271066599044958833388477675585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (685866159853560522083929835254033757814599680654750143775257193167096569841301627806088794960488667817567727400059895626865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1605442387324883023921 : Int) * (203861551789876676226701066303063049902317676985470621277618404033355375058202202729948319138802123 : Int) * (685866159853560522083929835254033757814599680654750143775257193167096569841301627806088794960488667817567727400059895626865 : Int) = (327287976389294890923743797589234102789331248048834809107724483268419712492198845476353978861604955939652793245894584283 : Int) * 1122420859575434607441969 * 611059705459318820757358633675989061600191547838476084266825755713698271066599044958833388477675585 := rfl
  have hBridge23 : ((q11EdgeS004G002082P06LogY ^ 2) * q11EdgeS004G002082P06LogH1) = N3.frac (327287976389294890923743797589234102789331248048834809107724483268419712492198845476353978861604955939652793245894584283) (685866159853560522083929835254033757814599680654750143775257193167096569841301627806088794960488667817567727400059895626865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (685866159853560522083929835254033757814599680654750143775257193167096569841301627806088794960488667817567727400059895626865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (685866159853560522083929835254033757814599680654750143775257193167096569841301627806088794960488667817567727400059895626865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 685866159853560522083929835254033757814599680654750143775257193167096569841301627806088794960488667817567727400059895626865 + (327287976389294890923743797589234102789331248048834809107724483268419712492198845476353978861604955939652793245894584283 : Int) * 1) * (685866159853560522083929835254033757814599680654750143775257193167096569841301627806088794960488667817567727400059895626865 : Int) = (686193447829949816974853579051622991917389011902798978584364917650364989553793826651565148939350272773507380193305790211148 : Int) * 1 * 685866159853560522083929835254033757814599680654750143775257193167096569841301627806088794960488667817567727400059895626865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082P06LogY ^ 2) * q11EdgeS004G002082P06LogH1)) = N3.frac (686193447829949816974853579051622991917389011902798978584364917650364989553793826651565148939350272773507380193305790211148) (685866159853560522083929835254033757814599680654750143775257193167096569841301627806088794960488667817567727400059895626865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (685866159853560522083929835254033757814599680654750143775257193167096569841301627806088794960488667817567727400059895626865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (685866159853560522083929835254033757814599680654750143775257193167096569841301627806088794960488667817567727400059895626865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (686193447829949816974853579051622991917389011902798978584364917650364989553793826651565148939350272773507380193305790211148 : Int) * 685866159853560522083929835254033757814599680654750143775257193167096569841301627806088794960488667817567727400059895626865 = (686193447829949816974853579051622991917389011902798978584364917650364989553793826651565148939350272773507380193305790211148 : Int) * 685866159853560522083929835254033757814599680654750143775257193167096569841301627806088794960488667817567727400059895626865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082P06LogY ^ 2) * q11EdgeS004G002082P06LogH1)) = q11EdgeS004G002082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P06LogY ^ 2) 0 5 q11EdgeS004G002082P06LogH1 q11EdgeS004G002082P06LogH0 q11EdgeS004G002082P06LogH1_exact hBridge32
theorem q11EdgeS004G002082P06LogP0_exact : (q11EdgeS004G002082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G002082P06LogP0 := by
  have hBridge1 : q11EdgeS004G002082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G002082P06LogP1_exact : (q11EdgeS004G002082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G002082P06LogP1 := by
  have hBridge1 : q11EdgeS004G002082P06LogP1 = N3.frac (1605442387324883023921) (1122420859575434607441969) := rfl
  have hBridge2 : q11EdgeS004G002082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082P06LogY = N3.frac (-40067972089) (1059443655687) := rfl
  have hInt4 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40067972089 : Int) * (-40067972089 : Int) * (1122420859575434607441969 : Int) = (1605442387324883023921 : Int) * 1059443655687 * 1059443655687 := rfl
  have hBridge8 : (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) = N3.frac (1605442387324883023921) (1122420859575434607441969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P06LogY ^ 2) = (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) := pow_two q11EdgeS004G002082P06LogY
  have hBridge10 : (q11EdgeS004G002082P06LogY ^ 2) = N3.frac (1605442387324883023921) (1122420859575434607441969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1605442387324883023921 : Int) * (1122420859575434607441969 : Int) = (1605442387324883023921 : Int) * 1 * 1122420859575434607441969 := rfl
  have hBridge15 : (q11EdgeS004G002082P06LogP0 * (q11EdgeS004G002082P06LogY ^ 2)) = N3.frac (1605442387324883023921) (1122420859575434607441969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1605442387324883023921 : Int) * 1122420859575434607441969 = (1605442387324883023921 : Int) * 1122420859575434607441969 := rfl
  have hBridge19 : (q11EdgeS004G002082P06LogP0 * (q11EdgeS004G002082P06LogY ^ 2)) = q11EdgeS004G002082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P06LogY ^ 2) 0 q11EdgeS004G002082P06LogP0 q11EdgeS004G002082P06LogP1 q11EdgeS004G002082P06LogP0_exact hBridge19
theorem q11EdgeS004G002082P06LogP2_exact : (q11EdgeS004G002082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G002082P06LogP2 := by
  have hBridge1 : q11EdgeS004G002082P06LogP2 = N3.frac (2577445259019419723944565658086053058214241) (1259828586010057494097810262704634964837702596961) := rfl
  have hBridge2 : q11EdgeS004G002082P06LogP1 = N3.frac (1605442387324883023921) (1122420859575434607441969) := rfl
  have hBridge3 : q11EdgeS004G002082P06LogY = N3.frac (-40067972089) (1059443655687) := rfl
  have hInt4 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40067972089 : Int) * (-40067972089 : Int) * (1122420859575434607441969 : Int) = (1605442387324883023921 : Int) * 1059443655687 * 1059443655687 := rfl
  have hBridge8 : (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) = N3.frac (1605442387324883023921) (1122420859575434607441969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P06LogY ^ 2) = (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) := pow_two q11EdgeS004G002082P06LogY
  have hBridge10 : (q11EdgeS004G002082P06LogY ^ 2) = N3.frac (1605442387324883023921) (1122420859575434607441969) := hBridge9.trans hBridge8
  have hInt11 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1259828586010057494097810262704634964837702596961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1605442387324883023921 : Int) * (1605442387324883023921 : Int) * (1259828586010057494097810262704634964837702596961 : Int) = (2577445259019419723944565658086053058214241 : Int) * 1122420859575434607441969 * 1122420859575434607441969 := rfl
  have hBridge15 : (q11EdgeS004G002082P06LogP1 * (q11EdgeS004G002082P06LogY ^ 2)) = N3.frac (2577445259019419723944565658086053058214241) (1259828586010057494097810262704634964837702596961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1259828586010057494097810262704634964837702596961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1259828586010057494097810262704634964837702596961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2577445259019419723944565658086053058214241 : Int) * 1259828586010057494097810262704634964837702596961 = (2577445259019419723944565658086053058214241 : Int) * 1259828586010057494097810262704634964837702596961 := rfl
  have hBridge19 : (q11EdgeS004G002082P06LogP1 * (q11EdgeS004G002082P06LogY ^ 2)) = q11EdgeS004G002082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P06LogY ^ 2) 1 q11EdgeS004G002082P06LogP1 q11EdgeS004G002082P06LogP2 q11EdgeS004G002082P06LogP1_exact hBridge19
theorem q11EdgeS004G002082P06LogP3_exact : (q11EdgeS004G002082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G002082P06LogP3 := by
  have hBridge1 : q11EdgeS004G002082P06LogP3 = N3.frac (4137939869839338690705518724973720414362047311221559464345858961) (1414057884427113082999519937577809409203492426534643432938487008403256209) := rfl
  have hBridge2 : q11EdgeS004G002082P06LogP2 = N3.frac (2577445259019419723944565658086053058214241) (1259828586010057494097810262704634964837702596961) := rfl
  have hBridge3 : q11EdgeS004G002082P06LogY = N3.frac (-40067972089) (1059443655687) := rfl
  have hInt4 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40067972089 : Int) * (-40067972089 : Int) * (1122420859575434607441969 : Int) = (1605442387324883023921 : Int) * 1059443655687 * 1059443655687 := rfl
  have hBridge8 : (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) = N3.frac (1605442387324883023921) (1122420859575434607441969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P06LogY ^ 2) = (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) := pow_two q11EdgeS004G002082P06LogY
  have hBridge10 : (q11EdgeS004G002082P06LogY ^ 2) = N3.frac (1605442387324883023921) (1122420859575434607441969) := hBridge9.trans hBridge8
  have hInt11 : (1259828586010057494097810262704634964837702596961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1414057884427113082999519937577809409203492426534643432938487008403256209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2577445259019419723944565658086053058214241 : Int) * (1605442387324883023921 : Int) * (1414057884427113082999519937577809409203492426534643432938487008403256209 : Int) = (4137939869839338690705518724973720414362047311221559464345858961 : Int) * 1259828586010057494097810262704634964837702596961 * 1122420859575434607441969 := rfl
  have hBridge15 : (q11EdgeS004G002082P06LogP2 * (q11EdgeS004G002082P06LogY ^ 2)) = N3.frac (4137939869839338690705518724973720414362047311221559464345858961) (1414057884427113082999519937577809409203492426534643432938487008403256209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1414057884427113082999519937577809409203492426534643432938487008403256209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1414057884427113082999519937577809409203492426534643432938487008403256209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4137939869839338690705518724973720414362047311221559464345858961 : Int) * 1414057884427113082999519937577809409203492426534643432938487008403256209 = (4137939869839338690705518724973720414362047311221559464345858961 : Int) * 1414057884427113082999519937577809409203492426534643432938487008403256209 := rfl
  have hBridge19 : (q11EdgeS004G002082P06LogP2 * (q11EdgeS004G002082P06LogY ^ 2)) = q11EdgeS004G002082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P06LogY ^ 2) 2 q11EdgeS004G002082P06LogP2 q11EdgeS004G002082P06LogP3 q11EdgeS004G002082P06LogP2_exact hBridge19
theorem q11EdgeS004G002082P06LogP4_exact : (q11EdgeS004G002082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G002082P06LogP4 := by
  have hBridge1 : q11EdgeS004G002082P06LogP4 = N3.frac (6643224063241683631824396194174308074596384947010023360867984839099179550443855206081) (1587168066128100833135996451106465095065432591788249569524222742113502002770387129763203606435521) := rfl
  have hBridge2 : q11EdgeS004G002082P06LogP3 = N3.frac (4137939869839338690705518724973720414362047311221559464345858961) (1414057884427113082999519937577809409203492426534643432938487008403256209) := rfl
  have hBridge3 : q11EdgeS004G002082P06LogY = N3.frac (-40067972089) (1059443655687) := rfl
  have hInt4 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40067972089 : Int) * (-40067972089 : Int) * (1122420859575434607441969 : Int) = (1605442387324883023921 : Int) * 1059443655687 * 1059443655687 := rfl
  have hBridge8 : (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) = N3.frac (1605442387324883023921) (1122420859575434607441969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P06LogY ^ 2) = (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) := pow_two q11EdgeS004G002082P06LogY
  have hBridge10 : (q11EdgeS004G002082P06LogY ^ 2) = N3.frac (1605442387324883023921) (1122420859575434607441969) := hBridge9.trans hBridge8
  have hInt11 : (1414057884427113082999519937577809409203492426534643432938487008403256209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1587168066128100833135996451106465095065432591788249569524222742113502002770387129763203606435521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4137939869839338690705518724973720414362047311221559464345858961 : Int) * (1605442387324883023921 : Int) * (1587168066128100833135996451106465095065432591788249569524222742113502002770387129763203606435521 : Int) = (6643224063241683631824396194174308074596384947010023360867984839099179550443855206081 : Int) * 1414057884427113082999519937577809409203492426534643432938487008403256209 * 1122420859575434607441969 := rfl
  have hBridge15 : (q11EdgeS004G002082P06LogP3 * (q11EdgeS004G002082P06LogY ^ 2)) = N3.frac (6643224063241683631824396194174308074596384947010023360867984839099179550443855206081) (1587168066128100833135996451106465095065432591788249569524222742113502002770387129763203606435521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1587168066128100833135996451106465095065432591788249569524222742113502002770387129763203606435521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1587168066128100833135996451106465095065432591788249569524222742113502002770387129763203606435521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6643224063241683631824396194174308074596384947010023360867984839099179550443855206081 : Int) * 1587168066128100833135996451106465095065432591788249569524222742113502002770387129763203606435521 = (6643224063241683631824396194174308074596384947010023360867984839099179550443855206081 : Int) * 1587168066128100833135996451106465095065432591788249569524222742113502002770387129763203606435521 := rfl
  have hBridge19 : (q11EdgeS004G002082P06LogP3 * (q11EdgeS004G002082P06LogY ^ 2)) = q11EdgeS004G002082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P06LogY ^ 2) 3 q11EdgeS004G002082P06LogP3 q11EdgeS004G002082P06LogP4 q11EdgeS004G002082P06LogP3_exact hBridge19
theorem q11EdgeS004G002082P06LogP5_exact : (q11EdgeS004G002082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G002082P06LogP5 := by
  have hBridge1 : q11EdgeS004G002082P06LogP5 = N3.frac (10665313499624838250025698510971236114976707401941361200557241708938840081010293897511382592431673907663601) (1781470545074183174243973598062425344972986183518831542273395306927523558029354877418412454442827708617059032207947780849) := rfl
  have hBridge2 : q11EdgeS004G002082P06LogP4 = N3.frac (6643224063241683631824396194174308074596384947010023360867984839099179550443855206081) (1587168066128100833135996451106465095065432591788249569524222742113502002770387129763203606435521) := rfl
  have hBridge3 : q11EdgeS004G002082P06LogY = N3.frac (-40067972089) (1059443655687) := rfl
  have hInt4 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40067972089 : Int) * (-40067972089 : Int) * (1122420859575434607441969 : Int) = (1605442387324883023921 : Int) * 1059443655687 * 1059443655687 := rfl
  have hBridge8 : (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) = N3.frac (1605442387324883023921) (1122420859575434607441969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P06LogY ^ 2) = (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) := pow_two q11EdgeS004G002082P06LogY
  have hBridge10 : (q11EdgeS004G002082P06LogY ^ 2) = N3.frac (1605442387324883023921) (1122420859575434607441969) := hBridge9.trans hBridge8
  have hInt11 : (1587168066128100833135996451106465095065432591788249569524222742113502002770387129763203606435521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1781470545074183174243973598062425344972986183518831542273395306927523558029354877418412454442827708617059032207947780849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6643224063241683631824396194174308074596384947010023360867984839099179550443855206081 : Int) * (1605442387324883023921 : Int) * (1781470545074183174243973598062425344972986183518831542273395306927523558029354877418412454442827708617059032207947780849 : Int) = (10665313499624838250025698510971236114976707401941361200557241708938840081010293897511382592431673907663601 : Int) * 1587168066128100833135996451106465095065432591788249569524222742113502002770387129763203606435521 * 1122420859575434607441969 := rfl
  have hBridge15 : (q11EdgeS004G002082P06LogP4 * (q11EdgeS004G002082P06LogY ^ 2)) = N3.frac (10665313499624838250025698510971236114976707401941361200557241708938840081010293897511382592431673907663601) (1781470545074183174243973598062425344972986183518831542273395306927523558029354877418412454442827708617059032207947780849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1781470545074183174243973598062425344972986183518831542273395306927523558029354877418412454442827708617059032207947780849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1781470545074183174243973598062425344972986183518831542273395306927523558029354877418412454442827708617059032207947780849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10665313499624838250025698510971236114976707401941361200557241708938840081010293897511382592431673907663601 : Int) * 1781470545074183174243973598062425344972986183518831542273395306927523558029354877418412454442827708617059032207947780849 = (10665313499624838250025698510971236114976707401941361200557241708938840081010293897511382592431673907663601 : Int) * 1781470545074183174243973598062425344972986183518831542273395306927523558029354877418412454442827708617059032207947780849 := rfl
  have hBridge19 : (q11EdgeS004G002082P06LogP4 * (q11EdgeS004G002082P06LogY ^ 2)) = q11EdgeS004G002082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P06LogY ^ 2) 4 q11EdgeS004G002082P06LogP4 q11EdgeS004G002082P06LogP5 q11EdgeS004G002082P06LogP4_exact hBridge19
theorem q11EdgeS004G002082P06LogP6_exact : (q11EdgeS004G002082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G002082P06LogP6 := by
  have hBridge1 : q11EdgeS004G002082P06LogP6 = N3.frac (17122546366406003225433740778504861784973413764458224097074536872094670293323395707957068319016185525871831690157132228903999521) (1999559700510482700932460657563533324184812940913760339776753609419089215650558995233128387301490334198913401538963412051832066246280914097051681) := rfl
  have hBridge2 : q11EdgeS004G002082P06LogP5 = N3.frac (10665313499624838250025698510971236114976707401941361200557241708938840081010293897511382592431673907663601) (1781470545074183174243973598062425344972986183518831542273395306927523558029354877418412454442827708617059032207947780849) := rfl
  have hBridge3 : q11EdgeS004G002082P06LogY = N3.frac (-40067972089) (1059443655687) := rfl
  have hInt4 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40067972089 : Int) * (-40067972089 : Int) * (1122420859575434607441969 : Int) = (1605442387324883023921 : Int) * 1059443655687 * 1059443655687 := rfl
  have hBridge8 : (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) = N3.frac (1605442387324883023921) (1122420859575434607441969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P06LogY ^ 2) = (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) := pow_two q11EdgeS004G002082P06LogY
  have hBridge10 : (q11EdgeS004G002082P06LogY ^ 2) = N3.frac (1605442387324883023921) (1122420859575434607441969) := hBridge9.trans hBridge8
  have hInt11 : (1781470545074183174243973598062425344972986183518831542273395306927523558029354877418412454442827708617059032207947780849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1999559700510482700932460657563533324184812940913760339776753609419089215650558995233128387301490334198913401538963412051832066246280914097051681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10665313499624838250025698510971236114976707401941361200557241708938840081010293897511382592431673907663601 : Int) * (1605442387324883023921 : Int) * (1999559700510482700932460657563533324184812940913760339776753609419089215650558995233128387301490334198913401538963412051832066246280914097051681 : Int) = (17122546366406003225433740778504861784973413764458224097074536872094670293323395707957068319016185525871831690157132228903999521 : Int) * 1781470545074183174243973598062425344972986183518831542273395306927523558029354877418412454442827708617059032207947780849 * 1122420859575434607441969 := rfl
  have hBridge15 : (q11EdgeS004G002082P06LogP5 * (q11EdgeS004G002082P06LogY ^ 2)) = N3.frac (17122546366406003225433740778504861784973413764458224097074536872094670293323395707957068319016185525871831690157132228903999521) (1999559700510482700932460657563533324184812940913760339776753609419089215650558995233128387301490334198913401538963412051832066246280914097051681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1999559700510482700932460657563533324184812940913760339776753609419089215650558995233128387301490334198913401538963412051832066246280914097051681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1999559700510482700932460657563533324184812940913760339776753609419089215650558995233128387301490334198913401538963412051832066246280914097051681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17122546366406003225433740778504861784973413764458224097074536872094670293323395707957068319016185525871831690157132228903999521 : Int) * 1999559700510482700932460657563533324184812940913760339776753609419089215650558995233128387301490334198913401538963412051832066246280914097051681 = (17122546366406003225433740778504861784973413764458224097074536872094670293323395707957068319016185525871831690157132228903999521 : Int) * 1999559700510482700932460657563533324184812940913760339776753609419089215650558995233128387301490334198913401538963412051832066246280914097051681 := rfl
  have hBridge19 : (q11EdgeS004G002082P06LogP5 * (q11EdgeS004G002082P06LogY ^ 2)) = q11EdgeS004G002082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P06LogY ^ 2) 5 q11EdgeS004G002082P06LogP5 q11EdgeS004G002082P06LogP6 q11EdgeS004G002082P06LogP5_exact hBridge19
def q11EdgeS004G002082P06LogPositive : QI := ⟨((678917027097 : Rat) / 1099511627776), ((678917027099 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G002082P06LogPositive_exact : logPos q11EdgeS004G002082P06LogArgument q11EdgeS004G002082P06LogK = q11EdgeS004G002082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G002082P06LogArgument q11EdgeS004G002082P06LogK q11EdgeS004G002082P06LogDown q11EdgeS004G002082P06LogUp q11EdgeS004G002082P06LogY q11EdgeS004G002082P06LogH0 q11EdgeS004G002082P06LogP6 q11EdgeS004G002082P06LogPositive
    q11EdgeS004G002082P06LogDown_exact q11EdgeS004G002082P06LogUp_exact q11EdgeS004G002082P06LogY_exact q11EdgeS004G002082P06LogH0_exact q11EdgeS004G002082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P06LogDown = N3.frac (509687841799) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G002082P06LogUp = N3.frac (1019375683599) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G002082P06LogY = N3.frac (-40067972089) (1059443655687) := rfl
  have hBridge7 : q11EdgeS004G002082P06LogH0 = N3.frac (686193447829949816974853579051622991917389011902798978584364917650364989553793826651565148939350272773507380193305790211148) (685866159853560522083929835254033757814599680654750143775257193167096569841301627806088794960488667817567727400059895626865) := rfl
  have hBridge8 : q11EdgeS004G002082P06LogP6 = N3.frac (17122546366406003225433740778504861784973413764458224097074536872094670293323395707957068319016185525871831690157132228903999521) (1999559700510482700932460657563533324184812940913760339776753609419089215650558995233128387301490334198913401538963412051832066246280914097051681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (509687841799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509687841798 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G002082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1059443655687 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1059443655686 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-40067972089 : Int) * 1 < (0 : Int) * 1059443655687 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40067972088 rfl
  have hBridge16 : q11EdgeS004G002082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G002082P06LogY) = N3.frac (40067972089) (1059443655687) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-40067972089) (1059443655687))
  have hInt18 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (685866159853560522083929835254033757814599680654750143775257193167096569841301627806088794960488667817567727400059895626865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (726636551707260476099702920096741174692005489653331266042847328067591507396426710001306562490268696956580541117432131765685520087231255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-40067972089 : Int) * (686193447829949816974853579051622991917389011902798978584364917650364989553793826651565148939350272773507380193305790211148 : Int) * (726636551707260476099702920096741174692005489653331266042847328067591507396426710001306562490268696956580541117432131765685520087231255 : Int) = (-27494379915305106884819091620302185130296615522676638254896042252205607862104187610335416715867014683283430328220887826822367480648172 : Int) * 1059443655687 * 685866159853560522083929835254033757814599680654750143775257193167096569841301627806088794960488667817567727400059895626865 := rfl
  have hBridge22 : (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogH0) = N3.frac (-27494379915305106884819091620302185130296615522676638254896042252205607862104187610335416715867014683283430328220887826822367480648172) (726636551707260476099702920096741174692005489653331266042847328067591507396426710001306562490268696956580541117432131765685520087231255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (726636551707260476099702920096741174692005489653331266042847328067591507396426710001306562490268696956580541117432131765685520087231255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (726636551707260476099702920096741174692005489653331266042847328067591507396426710001306562490268696956580541117432131765685520087231255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-27494379915305106884819091620302185130296615522676638254896042252205607862104187610335416715867014683283430328220887826822367480648172 : Int) * (726636551707260476099702920096741174692005489653331266042847328067591507396426710001306562490268696956580541117432131765685520087231255 : Int) = (-54988759830610213769638183240604370260593231045353276509792084504411215724208375220670833431734029366566860656441775653644734961296344 : Int) * 1 * 726636551707260476099702920096741174692005489653331266042847328067591507396426710001306562490268696956580541117432131765685520087231255 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogH0)) = N3.frac (-54988759830610213769638183240604370260593231045353276509792084504411215724208375220670833431734029366566860656441775653644734961296344) (726636551707260476099702920096741174692005489653331266042847328067591507396426710001306562490268696956580541117432131765685520087231255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1999559700510482700932460657563533324184812940913760339776753609419089215650558995233128387301490334198913401538963412051832066246280914097051681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2118420838873228672740859642733413611434805511327939784574879081424032035070825715854847145452105708686992170749575529032731877789770611298916445627208559847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40067972089 : Int) * (17122546366406003225433740778504861784973413764458224097074536872094670293323395707957068319016185525871831690157132228903999521 : Int) * (2118420838873228672740859642733413611434805511327939784574879081424032035070825715854847145452105708686992170749575529032731877789770611298916445627208559847 : Int) = (686065709901764104478723100431993933151117462321360543328089769943690612278539262277126208616606669589878339552521670172007811867897369369 : Int) * 1059443655687 * 1999559700510482700932460657563533324184812940913760339776753609419089215650558995233128387301490334198913401538963412051832066246280914097051681 := rfl
  have hBridge32 : ((-q11EdgeS004G002082P06LogY) * q11EdgeS004G002082P06LogP6) = N3.frac (686065709901764104478723100431993933151117462321360543328089769943690612278539262277126208616606669589878339552521670172007811867897369369) (2118420838873228672740859642733413611434805511327939784574879081424032035070825715854847145452105708686992170749575529032731877789770611298916445627208559847) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1059443655687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-40067972089 : Int) * (-40067972089 : Int) * (1122420859575434607441969 : Int) = (1605442387324883023921 : Int) * 1059443655687 * 1059443655687 := rfl
  have hBridge37 : (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) = N3.frac (1605442387324883023921) (1122420859575434607441969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G002082P06LogY ^ 2) = (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogY) := pow_two q11EdgeS004G002082P06LogY
  have hBridge39 : (q11EdgeS004G002082P06LogY ^ 2) = N3.frac (1605442387324883023921) (1122420859575434607441969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1122420859575434607441969 - (1605442387324883023921 : Int) * 1) * (1122420859575434607441969 : Int) = (1120815417188109724418048 : Int) * 1 * 1122420859575434607441969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G002082P06LogY ^ 2)) = N3.frac (1120815417188109724418048) (1122420859575434607441969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2118420838873228672740859642733413611434805511327939784574879081424032035070825715854847145452105708686992170749575529032731877789770611298916445627208559847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1122420859575434607441969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2115390778820526269976728613214771897006261354450491066627969815454285173277394594506853939924681242580508709591932972812548453079654491228688734035455770624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1120815417188109724418048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (686065709901764104478723100431993933151117462321360543328089769943690612278539262277126208616606669589878339552521670172007811867897369369 : Int) * 1122420859575434607441969 * (2115390778820526269976728613214771897006261354450491066627969815454285173277394594506853939924681242580508709591932972812548453079654491228688734035455770624 : Int) = (686065709901764104478723100431993933151117462321360543328089769943690612278539262277126208616606669589878339552521670172007811867897369369 : Int) * 2118420838873228672740859642733413611434805511327939784574879081424032035070825715854847145452105708686992170749575529032731877789770611298916445627208559847 * (1120815417188109724418048 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G002082P06LogY) * q11EdgeS004G002082P06LogP6) / ((1 : Rat) - (q11EdgeS004G002082P06LogY ^ 2))) = N3.frac (686065709901764104478723100431993933151117462321360543328089769943690612278539262277126208616606669589878339552521670172007811867897369369) (2115390778820526269976728613214771897006261354450491066627969815454285173277394594506853939924681242580508709591932972812548453079654491228688734035455770624) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2115390778820526269976728613214771897006261354450491066627969815454285173277394594506853939924681242580508709591932972812548453079654491228688734035455770624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1057695389410263134988364306607385948503130677225245533313984907727142586638697297253426969962340621290254354795966486406274226539827245614344367017727885312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (686065709901764104478723100431993933151117462321360543328089769943690612278539262277126208616606669589878339552521670172007811867897369369 : Int) * (1057695389410263134988364306607385948503130677225245533313984907727142586638697297253426969962340621290254354795966486406274226539827245614344367017727885312 : Int) = (686065709901764104478723100431993933151117462321360543328089769943690612278539262277126208616606669589878339552521670172007811867897369369 : Int) * 1 * 2115390778820526269976728613214771897006261354450491066627969815454285173277394594506853939924681242580508709591932972812548453079654491228688734035455770624 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G002082P06LogY) * q11EdgeS004G002082P06LogP6) / ((1 : Rat) - (q11EdgeS004G002082P06LogY ^ 2)))) = N3.frac (686065709901764104478723100431993933151117462321360543328089769943690612278539262277126208616606669589878339552521670172007811867897369369) (1057695389410263134988364306607385948503130677225245533313984907727142586638697297253426969962340621290254354795966486406274226539827245614344367017727885312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G002082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G002082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G002082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G002082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1019375683599 : Int) * 549755813888 - (509687841799 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G002082P06LogUp - q11EdgeS004G002082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1019375683598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (509687841799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1019375683598 : Int) = (1 : Int) * 1099511627776 * (509687841799 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G002082P06LogUp - q11EdgeS004G002082P06LogDown) / q11EdgeS004G002082P06LogDown) = N3.frac (1) (1019375683598) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (726636551707260476099702920096741174692005489653331266042847328067591507396426710001306562490268696956580541117432131765685520087231255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1057695389410263134988364306607385948503130677225245533313984907727142586638697297253426969962340621290254354795966486406274226539827245614344367017727885312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (407212724922951306970520258043843590173705310731719530325884189474949895855898459442569383435501139196747926596447097266415577217833489561522581301825235845120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-54988759830610213769638183240604370260593231045353276509792084504411215724208375220670833431734029366566860656441775653644734961296344 : Int) * 1057695389410263134988364306607385948503130677225245533313984907727142586638697297253426969962340621290254354795966486406274226539827245614344367017727885312 - (686065709901764104478723100431993933151117462321360543328089769943690612278539262277126208616606669589878339552521670172007811867897369369 : Int) * 726636551707260476099702920096741174692005489653331266042847328067591507396426710001306562490268696956580541117432131765685520087231255) * (407212724922951306970520258043843590173705310731719530325884189474949895855898459442569383435501139196747926596447097266415577217833489561522581301825235845120 : Int) = (-30816124895101078548386537022876667954743602582196241798454740571679516152954860919887908069662220763455262049920076296965428422461364404729471625715022215321 : Int) * 726636551707260476099702920096741174692005489653331266042847328067591507396426710001306562490268696956580541117432131765685520087231255 * 1057695389410263134988364306607385948503130677225245533313984907727142586638697297253426969962340621290254354795966486406274226539827245614344367017727885312 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P06LogY) * q11EdgeS004G002082P06LogP6) / ((1 : Rat) - (q11EdgeS004G002082P06LogY ^ 2))))) = N3.frac (-30816124895101078548386537022876667954743602582196241798454740571679516152954860919887908069662220763455262049920076296965428422461364404729471625715022215321) (407212724922951306970520258043843590173705310731719530325884189474949895855898459442569383435501139196747926596447097266415577217833489561522581301825235845120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G002082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (407212724922951306970520258043843590173705310731719530325884189474949895855898459442569383435501139196747926596447097266415577217833489561522581301825235845120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (38834831707282190987636590771087988870020419190570786507213992068762769303884359306580484717893709106135170611996373869554097863944386440422304277594112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-30816124895101078548386537022876667954743602582196241798454740571679516152954860919887908069662220763455262049920076296965428422461364404729471625715022215321 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 407212724922951306970520258043843590173705310731719530325884189474949895855898459442569383435501139196747926596447097266415577217833489561522581301825235845120) * (38834831707282190987636590771087988870020419190570786507213992068762769303884359306580484717893709106135170611996373869554097863944386440422304277594112000000000000000000000 : Int) = (23979399421060103646380004886581263325029623599461216754236716218400652133990661317317621319780086947139799908755610636771870728098557459082390921867129355262938987136337079 : Int) * 407212724922951306970520258043843590173705310731719530325884189474949895855898459442569383435501139196747926596447097266415577217833489561522581301825235845120 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P06LogY) * q11EdgeS004G002082P06LogP6) / ((1 : Rat) - (q11EdgeS004G002082P06LogY ^ 2))))) + ((q11EdgeS004G002082P06LogK : Rat) * L2.lo)) = N3.frac (23979399421060103646380004886581263325029623599461216754236716218400652133990661317317621319780086947139799908755610636771870728098557459082390921867129355262938987136337079) (38834831707282190987636590771087988870020419190570786507213992068762769303884359306580484717893709106135170611996373869554097863944386440422304277594112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (726636551707260476099702920096741174692005489653331266042847328067591507396426710001306562490268696956580541117432131765685520087231255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1057695389410263134988364306607385948503130677225245533313984907727142586638697297253426969962340621290254354795966486406274226539827245614344367017727885312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (135737574974317102323506752681281196724568436910573176775294729824983298618632819814189794478500379732249308865482365755471859072611163187174193767275078615040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-54988759830610213769638183240604370260593231045353276509792084504411215724208375220670833431734029366566860656441775653644734961296344 : Int) * 1057695389410263134988364306607385948503130677225245533313984907727142586638697297253426969962340621290254354795966486406274226539827245614344367017727885312 + (686065709901764104478723100431993933151117462321360543328089769943690612278539262277126208616606669589878339552521670172007811867897369369 : Int) * 726636551707260476099702920096741174692005489653331266042847328067591507396426710001306562490268696956580541117432131765685520087231255) * (135737574974317102323506752681281196724568436910573176775294729824983298618632819814189794478500379732249308865482365755471859072611163187174193767275078615040 : Int) = (-10272041631700359340038646799506102502042271749853637757364764861410632596775246021082045538395662936689360471710980237586368989006559457427818829144682600397 : Int) * 726636551707260476099702920096741174692005489653331266042847328067591507396426710001306562490268696956580541117432131765685520087231255 * 1057695389410263134988364306607385948503130677225245533313984907727142586638697297253426969962340621290254354795966486406274226539827245614344367017727885312 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P06LogY) * q11EdgeS004G002082P06LogP6) / ((1 : Rat) - (q11EdgeS004G002082P06LogY ^ 2))))) = N3.frac (-10272041631700359340038646799506102502042271749853637757364764861410632596775246021082045538395662936689360471710980237586368989006559457427818829144682600397) (135737574974317102323506752681281196724568436910573176775294729824983298618632819814189794478500379732249308865482365755471859072611163187174193767275078615040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (135737574974317102323506752681281196724568436910573176775294729824983298618632819814189794478500379732249308865482365755471859072611163187174193767275078615040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1019375683598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (135737574974317102323506752681281196724568436910573176775294729824983298618632819814189794478500379732249308865482365755471859072611163187174193767275078615040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10272041631700359340038646799506102502042271749853637757364764861410632596775246021082045538395662936689360471710980237586368989006559457427818829144682600397 : Int) * 1019375683598 + (1 : Int) * 135737574974317102323506752681281196724568436910573176775294729824983298618632819814189794478500379732249308865482365755471859072611163187174193767275078615040) * (135737574974317102323506752681281196724568436910573176775294729824983298618632819814189794478500379732249308865482365755471859072611163187174193767275078615040 : Int) = (-10272041631567201783743781873187100318484673691123876202134321163699344933467671049273832425789092790420949405185922182926556538812077023559214698695017043917 : Int) * 135737574974317102323506752681281196724568436910573176775294729824983298618632819814189794478500379732249308865482365755471859072611163187174193767275078615040 * 1019375683598 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P06LogY) * q11EdgeS004G002082P06LogP6) / ((1 : Rat) - (q11EdgeS004G002082P06LogY ^ 2))))) + ((q11EdgeS004G002082P06LogUp - q11EdgeS004G002082P06LogDown) / q11EdgeS004G002082P06LogDown)) = N3.frac (-10272041631567201783743781873187100318484673691123876202134321163699344933467671049273832425789092790420949405185922182926556538812077023559214698695017043917) (135737574974317102323506752681281196724568436910573176775294729824983298618632819814189794478500379732249308865482365755471859072611163187174193767275078615040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G002082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (135737574974317102323506752681281196724568436910573176775294729824983298618632819814189794478500379732249308865482365755471859072611163187174193767275078615040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12944943902427396995878863590362662956673473063523595502404664022920923101294786435526828239297903035378390203998791289851365954648128813474101425864704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-10272041631567201783743781873187100318484673691123876202134321163699344933467671049273832425789092790420949405185922182926556538812077023559214698695017043917 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 135737574974317102323506752681281196724568436910573176775294729824983298618632819814189794478500379732249308865482365755471859072611163187174193767275078615040) * (12944943902427396995878863590362662956673473063523595502404664022920923101294786435526828239297903035378390203998791289851365954648128813474101425864704000000000000000000000 : Int) = (7993133140366066793080266449221187147436864462571300028964064020969709491837553939063319575571952990165570942847920820809031103086099951854261224737970825238972908498654147 : Int) * 135737574974317102323506752681281196724568436910573176775294729824983298618632819814189794478500379732249308865482365755471859072611163187174193767275078615040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P06LogY) * q11EdgeS004G002082P06LogP6) / ((1 : Rat) - (q11EdgeS004G002082P06LogY ^ 2))))) + ((q11EdgeS004G002082P06LogUp - q11EdgeS004G002082P06LogDown) / q11EdgeS004G002082P06LogDown)) + ((q11EdgeS004G002082P06LogK : Rat) * L2.hi)) = N3.frac (7993133140366066793080266449221187147436864462571300028964064020969709491837553939063319575571952990165570942847920820809031103086099951854261224737970825238972908498654147) (12944943902427396995878863590362662956673473063523595502404664022920923101294786435526828239297903035378390203998791289851365954648128813474101425864704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (38834831707282190987636590771087988870020419190570786507213992068762769303884359306580484717893709106135170611996373869554097863944386440422304277594112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (678917027097 : Int) * 38834831707282190987636590771087988870020419190570786507213992068762769303884359306580484717893709106135170611996373869554097863944386440422304277594112000000000000000000000 ≤ (23979399421060103646380004886581263325029623599461216754236716218400652133990661317317621319780086947139799908755610636771870728098557459082390921867129355262938987136337079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20328544783751774180354834366924260716141200017571354392924016433982689086427201690127119624684589781357494148097263417370384919917228445551883921854574232046706569515106304 rfl
  have hInt115 : (23979399421060103646380004886581263325029623599461216754236716218400652133990661317317621319780086947139799908755610636771870728098557459082390921867129355262938987136337079 : Int) * 1099511627776 < ((678917027097 : Int)+1) * 38834831707282190987636590771087988870020419190570786507213992068762769303884359306580484717893709106135170611996373869554097863944386440422304277594112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18506286923530416807281756404163728153879219172999432114289975634780080217457157616453365093209119324777676463899110452183712944027157994870420355739537767953293430484893695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P06LogY) * q11EdgeS004G002082P06LogP6) / ((1 : Rat) - (q11EdgeS004G002082P06LogY ^ 2))))) + ((q11EdgeS004G002082P06LogK : Rat) * L2.lo))) = N3.frac (678917027097) 1099511627776 := root129_rdn_cert (678917027097 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12944943902427396995878863590362662956673473063523595502404664022920923101294786435526828239297903035378390203998791289851365954648128813474101425864704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((678917027099 : Int)-1) * 12944943902427396995878863590362662956673473063523595502404664022920923101294786435526828239297903035378390203998791289851365954648128813474101425864704000000000000000000000 < (7993133140366066793080266449221187147436864462571300028964064020969709491837553939063319575571952990165570942847920820809031103086099951854261224737970825238972908498654147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7793837945729710103293509742111839625235558238295770093691039087219995571020741625797414863730432311259352813633609171452306430322883468577977483952134817720325473222787071 rfl
  have hInt119 : (7993133140366066793080266449221187147436864462571300028964064020969709491837553939063319575571952990165570942847920820809031103086099951854261224737970825238972908498654147 : Int) * 1099511627776 ≤ (678917027099 : Int) * 12944943902427396995878863590362662956673473063523595502404664022920923101294786435526828239297903035378390203998791289851365954648128813474101425864704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5151105956697686892585353848250823331437914825227825408713624935700927530274044809729413375567470724119037390365182118399059524325245344896123941912569182279674526777212928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P06LogY) * q11EdgeS004G002082P06LogP6) / ((1 : Rat) - (q11EdgeS004G002082P06LogY ^ 2))))) + ((q11EdgeS004G002082P06LogUp - q11EdgeS004G002082P06LogDown) / q11EdgeS004G002082P06LogDown)) + ((q11EdgeS004G002082P06LogK : Rat) * L2.hi))) = N3.frac (678917027099) 1099511627776 := root129_rup_cert (678917027099 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G002082P06LogPositive.lo = N3.frac (678917027097) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G002082P06LogPositive.hi = N3.frac (678917027099) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (678917027097 : Int) * 1099511627776 = (678917027097 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P06LogY) * q11EdgeS004G002082P06LogP6) / ((1 : Rat) - (q11EdgeS004G002082P06LogY ^ 2))))) + ((q11EdgeS004G002082P06LogK : Rat) * L2.lo))) = q11EdgeS004G002082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (678917027099 : Int) * 1099511627776 = (678917027099 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G002082P06LogY * q11EdgeS004G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P06LogY) * q11EdgeS004G002082P06LogP6) / ((1 : Rat) - (q11EdgeS004G002082P06LogY ^ 2))))) + ((q11EdgeS004G002082P06LogUp - q11EdgeS004G002082P06LogDown) / q11EdgeS004G002082P06LogDown)) + ((q11EdgeS004G002082P06LogK : Rat) * L2.hi))) = q11EdgeS004G002082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G002082P06LogValue : QI := ⟨((678917027097 : Rat) / 1099511627776), ((678917027099 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G002082P06LogValue_exact : logI q11EdgeS004G002082P06LogArgument = q11EdgeS004G002082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G002082P06LogArgument q11EdgeS004G002082P06LogK q11EdgeS004G002082P06LogPositive q11EdgeS004G002082P06LogValue q11EdgeS004G002082P06LogK_exact q11EdgeS004G002082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P06LogArgument = N3.frac (85108761505123309856185299318263476701121) (45899698416464698554626229918678025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45899698416464698554626229918678025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45899698416464698554626229918678024999999 rfl
  have hInt7 : (0 : Int) * 45899698416464698554626229918678025000000 < (85108761505123309856185299318263476701121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85108761505123309856185299318263476701120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G002082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082P06LogPositive.lo = N3.frac (678917027097) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G002082P06LogPositive.hi = N3.frac (678917027099) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G002082P06LogValue.lo = N3.frac (678917027097) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G002082P06LogValue.hi = N3.frac (678917027099) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (678917027097 : Int) * 1099511627776 = (678917027097 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G002082P06LogPositive.lo = q11EdgeS004G002082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (678917027099 : Int) * 1099511627776 = (678917027099 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G002082P06LogPositive.hi = q11EdgeS004G002082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G002082P06AtanMagnitude : Rat := ((264898680197848801761 : Rat) / 122218864070000000000)
def q11EdgeS004G002082P06AtanReduced : Rat := ((122218864070000000000 : Rat) / 264898680197848801761)
def q11EdgeS004G002082P06AtanRatio : Rat := ((-20460952057848801761 : Rat) / 652016224465697603522)
def q11EdgeS004G002082P06AtanDown : Rat := ((-34503826529 : Rat) / 1099511627776)
def q11EdgeS004G002082P06AtanUp : Rat := ((-1078244579 : Rat) / 34359738368)
def q11EdgeS004G002082P06AtanIndex : Nat := 2
theorem q11EdgeS004G002082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G002082P06AtanArgument = q11EdgeS004G002082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G002082P06AtanArgument = N3.frac (264898680197848801761) (122218864070000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (0 : Int) * 122218864070000000000 ≤ (264898680197848801761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264898680197848801761 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G002082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G002082P06AtanMagnitude = N3.frac (264898680197848801761) (122218864070000000000) := rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (264898680197848801761 : Int) * 122218864070000000000 = (264898680197848801761 : Int) * 122218864070000000000 := rfl
  have hBridge11 : q11EdgeS004G002082P06AtanArgument = q11EdgeS004G002082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G002082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G002082P06AtanMagnitude = q11EdgeS004G002082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G002082P06AtanMagnitude = N3.frac (264898680197848801761) (122218864070000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (1 : Int) * 122218864070000000000 < (264898680197848801761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142679816127848801760 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G002082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (264898680197848801761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (264898680197848801761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 122218864070000000000 * (264898680197848801761 : Int) = (122218864070000000000 : Int) * 1 * (264898680197848801761 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G002082P06AtanMagnitude) = N3.frac (122218864070000000000) (264898680197848801761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G002082P06AtanReduced = N3.frac (122218864070000000000) (264898680197848801761) := rfl
  have hInt14 : (264898680197848801761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (264898680197848801761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (122218864070000000000 : Int) * 264898680197848801761 = (122218864070000000000 : Int) * 264898680197848801761 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G002082P06AtanMagnitude) = q11EdgeS004G002082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G002082P06AtanIndex_exact : atIdx q11EdgeS004G002082P06AtanReduced = q11EdgeS004G002082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G002082P06AtanReduced = N3.frac (122218864070000000000) (264898680197848801761) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (264898680197848801761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264898680197848801760 rfl
  have hInt12 : (1 : Int) * 264898680197848801761 ≤ (122218864070000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 712852232362151198239 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G002082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (264898680197848801761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264898680197848801760 rfl
  have hInt24 : (3 : Int) * 264898680197848801761 ≤ (122218864070000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183054871966453594717 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G002082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (264898680197848801761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264898680197848801760 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (122218864070000000000 : Int) * 8 < (5 : Int) * 264898680197848801761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346742488429244008804 rfl
  have hBridge37 : q11EdgeS004G002082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G002082P06AtanIndex]
theorem q11EdgeS004G002082P06AtanRatio_exact : (q11EdgeS004G002082P06AtanReduced - (q11EdgeS004G002082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G002082P06AtanReduced * ((q11EdgeS004G002082P06AtanIndex : Rat) / 4)) = q11EdgeS004G002082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G002082P06AtanReduced = N3.frac (122218864070000000000) (264898680197848801761) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G002082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G002082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G002082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G002082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (264898680197848801761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (529797360395697603522 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((122218864070000000000 : Int) * 2 - (1 : Int) * 264898680197848801761) * (529797360395697603522 : Int) = (-20460952057848801761 : Int) * 264898680197848801761 * 2 := rfl
  have hBridge16 : (q11EdgeS004G002082P06AtanReduced - ((q11EdgeS004G002082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-20460952057848801761) (529797360395697603522) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (264898680197848801761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (264898680197848801761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122218864070000000000 : Int) * (1 : Int) * (264898680197848801761 : Int) = (61109432035000000000 : Int) * 264898680197848801761 * 2 := rfl
  have hBridge22 : (q11EdgeS004G002082P06AtanReduced * ((q11EdgeS004G002082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (61109432035000000000) (264898680197848801761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (264898680197848801761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (264898680197848801761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 264898680197848801761 + (61109432035000000000 : Int) * 1) * (264898680197848801761 : Int) = (326008112232848801761 : Int) * 1 * 264898680197848801761 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G002082P06AtanReduced * ((q11EdgeS004G002082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (326008112232848801761) (264898680197848801761) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (529797360395697603522 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (264898680197848801761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (652016224465697603522 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (326008112232848801761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-20460952057848801761 : Int) * 264898680197848801761 * (652016224465697603522 : Int) = (-20460952057848801761 : Int) * 529797360395697603522 * (326008112232848801761 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082P06AtanReduced - ((q11EdgeS004G002082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082P06AtanReduced * ((q11EdgeS004G002082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-20460952057848801761) (652016224465697603522) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G002082P06AtanRatio = N3.frac (-20460952057848801761) (652016224465697603522) := rfl
  have hInt35 : (652016224465697603522 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (652016224465697603522 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-20460952057848801761 : Int) * 652016224465697603522 = (-20460952057848801761 : Int) * 652016224465697603522 := rfl
  have hBridge38 : ((q11EdgeS004G002082P06AtanReduced - ((q11EdgeS004G002082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082P06AtanReduced * ((q11EdgeS004G002082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G002082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G002082P06AtanDown_exact : rdn q11EdgeS004G002082P06AtanRatio = q11EdgeS004G002082P06AtanDown := by
  have hBridge1 : q11EdgeS004G002082P06AtanRatio = N3.frac (-20460952057848801761) (652016224465697603522) := rfl
  have hInt2 : 0 < (652016224465697603522 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-34503826529 : Int) * 652016224465697603522 ≤ (-20460952057848801761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85922881765862121602 rfl
  have hInt4 : (-20460952057848801761 : Int) * 1099511627776 < ((-34503826529 : Int)+1) * 652016224465697603522 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566093342699835481919 rfl
  have hBridge5 : (rdn q11EdgeS004G002082P06AtanRatio) = N3.frac (-34503826529) 1099511627776 := root129_rdn_cert (-34503826529 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082P06AtanDown = N3.frac (-34503826529) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-34503826529 : Int) * 1099511627776 = (-34503826529 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G002082P06AtanRatio) = q11EdgeS004G002082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G002082P06AtanUp_exact : rup q11EdgeS004G002082P06AtanRatio = q11EdgeS004G002082P06AtanUp := by
  have hBridge1 : q11EdgeS004G002082P06AtanRatio = N3.frac (-20460952057848801761) (652016224465697603522) := rfl
  have hInt2 : 0 < (652016224465697603522 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-34503826528 : Int)-1) * 652016224465697603522 < (-20460952057848801761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85922881765862121601 rfl
  have hInt4 : (-20460952057848801761 : Int) * 1099511627776 ≤ (-34503826528 : Int) * 652016224465697603522 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566093342699835481920 rfl
  have hBridge5 : (rup q11EdgeS004G002082P06AtanRatio) = N3.frac (-34503826528) 1099511627776 := root129_rup_cert (-34503826528 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082P06AtanUp = N3.frac (-1078244579) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-34503826528 : Int) * 34359738368 = (-1078244579 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G002082P06AtanRatio) = q11EdgeS004G002082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G002082P06AtanH0 : Rat := ((8944560486193642011413830244811924157961996695949838164221333333477642921619590782497292623541343899221157695796959729122693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G002082P06AtanH1 : Rat := ((2465608355878632602599323271972666628172524416532554846819187352757304496356779609019944484146487867 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G002082P06AtanH2 : Rat := ((1223564405612011231855144758754908786727729544046929704849703676550985420293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G002082P06AtanH3 : Rat := ((144577929663232318159980932730252640952043688892095 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G002082P06AtanH4 : Rat := ((13287469389354631004077367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G002082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082P06AtanP1 : Rat := ((1190514045143324187841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G002082P06AtanP2 : Rat := ((1417323691683520942246399276510282252241281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G002082P06AtanP3 : Rat := ((1687343761463618143814320714414109850619923951779802901298464321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G002082P06AtanP4 : Rat := ((2008806447007404330948129786575971177634376617916816532089594008377546328147840520961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G002082P06AtanP5 : Rat := ((2391512289136773627534677708048192829647776971729840095546102964079259742196314554206328317689725661835201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G002082P06AtanP6 : Rat := ((2847128969350191486117931383113258218133665434468969879916059272311432264987014322923321511155830329087207029810671392909991041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G002082P06AtanH6_exact : hsum (-q11EdgeS004G002082P06AtanDown ^ 2) 6 0 = q11EdgeS004G002082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G002082P06AtanDown = N3.frac (-34503826529) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34503826529 : Int) * (-34503826529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1190514045143324187841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P06AtanDown ^ 2) = (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) := pow_two q11EdgeS004G002082P06AtanDown
  have hBridge8 : (q11EdgeS004G002082P06AtanDown ^ 2) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P06AtanDown ^ 2)) = N3.frac (-1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G002082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G002082P06AtanH5_exact : hsum (-q11EdgeS004G002082P06AtanDown ^ 2) 5 1 = q11EdgeS004G002082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G002082P06AtanDown = N3.frac (-34503826529) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34503826529 : Int) * (-34503826529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1190514045143324187841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P06AtanDown ^ 2) = (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) := pow_two q11EdgeS004G002082P06AtanDown
  have hBridge8 : (q11EdgeS004G002082P06AtanDown ^ 2) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P06AtanDown ^ 2)) = N3.frac (-1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1190514045143324187841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P06AtanDown ^ 2)) * q11EdgeS004G002082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082P06AtanDown ^ 2)) * q11EdgeS004G002082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082P06AtanDown ^ 2)) * q11EdgeS004G002082P06AtanH6)) = q11EdgeS004G002082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P06AtanDown ^ 2) 5 0 q11EdgeS004G002082P06AtanH6 q11EdgeS004G002082P06AtanH5 q11EdgeS004G002082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7fa1389fb447dd70 : q11EdgeS004G002082P06AtanH4 = N3.frac (13287469389354631004077367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G002082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P06AtanH4_exact : hsum (-q11EdgeS004G002082P06AtanDown ^ 2) 4 2 = q11EdgeS004G002082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G002082P06AtanDown = N3.frac (-34503826529) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34503826529 : Int) * (-34503826529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1190514045143324187841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P06AtanDown ^ 2) = (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) := pow_two q11EdgeS004G002082P06AtanDown
  have hBridge8 : (q11EdgeS004G002082P06AtanDown ^ 2) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P06AtanDown ^ 2)) = N3.frac (-1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P06AtanH4 = N3.frac (13287469389354631004077367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7fa1389fb447dd70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1190514045143324187841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1190514045143324187841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P06AtanDown ^ 2)) * q11EdgeS004G002082P06AtanH5) = N3.frac (-1190514045143324187841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1190514045143324187841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287469389354631004077367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082P06AtanDown ^ 2)) * q11EdgeS004G002082P06AtanH5)) = N3.frac (13287469389354631004077367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287469389354631004077367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287469389354631004077367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082P06AtanDown ^ 2)) * q11EdgeS004G002082P06AtanH5)) = q11EdgeS004G002082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P06AtanDown ^ 2) 4 1 q11EdgeS004G002082P06AtanH5 q11EdgeS004G002082P06AtanH4 q11EdgeS004G002082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6357042e91c219be : q11EdgeS004G002082P06AtanH3 = N3.frac (144577929663232318159980932730252640952043688892095) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G002082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P06AtanH3_exact : hsum (-q11EdgeS004G002082P06AtanDown ^ 2) 3 3 = q11EdgeS004G002082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G002082P06AtanDown = N3.frac (-34503826529) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34503826529 : Int) * (-34503826529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1190514045143324187841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P06AtanDown ^ 2) = (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) := pow_two q11EdgeS004G002082P06AtanDown
  have hBridge8 : (q11EdgeS004G002082P06AtanDown ^ 2) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P06AtanDown ^ 2)) = N3.frac (-1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P06AtanH3 = N3.frac (144577929663232318159980932730252640952043688892095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6357042e91c219be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P06AtanH4 = N3.frac (13287469389354631004077367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7fa1389fb447dd70
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1190514045143324187841 : Int) * (13287469389354631004077367 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-15818918932438677454837958379911141984804694647 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P06AtanDown ^ 2)) * q11EdgeS004G002082P06AtanH4) = N3.frac (-15818918932438677454837958379911141984804694647) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-15818918932438677454837958379911141984804694647 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144577929663232318159980932730252640952043688892095 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082P06AtanDown ^ 2)) * q11EdgeS004G002082P06AtanH4)) = N3.frac (144577929663232318159980932730252640952043688892095) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144577929663232318159980932730252640952043688892095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144577929663232318159980932730252640952043688892095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082P06AtanDown ^ 2)) * q11EdgeS004G002082P06AtanH4)) = q11EdgeS004G002082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P06AtanDown ^ 2) 3 2 q11EdgeS004G002082P06AtanH4 q11EdgeS004G002082P06AtanH3 q11EdgeS004G002082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8b31041c5db15f11 : q11EdgeS004G002082P06AtanH2 = N3.frac (1223564405612011231855144758754908786727729544046929704849703676550985420293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G002082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P06AtanH2_exact : hsum (-q11EdgeS004G002082P06AtanDown ^ 2) 2 4 = q11EdgeS004G002082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G002082P06AtanDown = N3.frac (-34503826529) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34503826529 : Int) * (-34503826529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1190514045143324187841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P06AtanDown ^ 2) = (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) := pow_two q11EdgeS004G002082P06AtanDown
  have hBridge8 : (q11EdgeS004G002082P06AtanDown ^ 2) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P06AtanDown ^ 2)) = N3.frac (-1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P06AtanH2 = N3.frac (1223564405612011231855144758754908786727729544046929704849703676550985420293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b31041c5db15f11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P06AtanH3 = N3.frac (144577929663232318159980932730252640952043688892095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6357042e91c219be
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1190514045143324187841 : Int) * (144577929663232318159980932730252640952043688892095 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-172122055881821709216081851986748948143359297574846625713884188960016895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P06AtanDown ^ 2)) * q11EdgeS004G002082P06AtanH3) = N3.frac (-172122055881821709216081851986748948143359297574846625713884188960016895) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-172122055881821709216081851986748948143359297574846625713884188960016895 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223564405612011231855144758754908786727729544046929704849703676550985420293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082P06AtanDown ^ 2)) * q11EdgeS004G002082P06AtanH3)) = N3.frac (1223564405612011231855144758754908786727729544046929704849703676550985420293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223564405612011231855144758754908786727729544046929704849703676550985420293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223564405612011231855144758754908786727729544046929704849703676550985420293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082P06AtanDown ^ 2)) * q11EdgeS004G002082P06AtanH3)) = q11EdgeS004G002082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P06AtanDown ^ 2) 2 3 q11EdgeS004G002082P06AtanH3 q11EdgeS004G002082P06AtanH2 q11EdgeS004G002082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_45d2d272de1506cd : q11EdgeS004G002082P06AtanH1 = N3.frac (2465608355878632602599323271972666628172524416532554846819187352757304496356779609019944484146487867) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G002082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P06AtanH1_exact : hsum (-q11EdgeS004G002082P06AtanDown ^ 2) 1 5 = q11EdgeS004G002082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G002082P06AtanDown = N3.frac (-34503826529) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34503826529 : Int) * (-34503826529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1190514045143324187841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P06AtanDown ^ 2) = (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) := pow_two q11EdgeS004G002082P06AtanDown
  have hBridge8 : (q11EdgeS004G002082P06AtanDown ^ 2) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P06AtanDown ^ 2)) = N3.frac (-1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P06AtanH1 = N3.frac (2465608355878632602599323271972666628172524416532554846819187352757304496356779609019944484146487867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45d2d272de1506cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P06AtanH2 = N3.frac (1223564405612011231855144758754908786727729544046929704849703676550985420293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b31041c5db15f11
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1190514045143324187841 : Int) * (1223564405612011231855144758754908786727729544046929704849703676550985420293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1456670610018542566926798653166064193599306789379102469645704277359286919860226256576726265257413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P06AtanDown ^ 2)) * q11EdgeS004G002082P06AtanH2) = N3.frac (-1456670610018542566926798653166064193599306789379102469645704277359286919860226256576726265257413) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1456670610018542566926798653166064193599306789379102469645704277359286919860226256576726265257413 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465608355878632602599323271972666628172524416532554846819187352757304496356779609019944484146487867 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082P06AtanDown ^ 2)) * q11EdgeS004G002082P06AtanH2)) = N3.frac (2465608355878632602599323271972666628172524416532554846819187352757304496356779609019944484146487867) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465608355878632602599323271972666628172524416532554846819187352757304496356779609019944484146487867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465608355878632602599323271972666628172524416532554846819187352757304496356779609019944484146487867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082P06AtanDown ^ 2)) * q11EdgeS004G002082P06AtanH2)) = q11EdgeS004G002082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P06AtanDown ^ 2) 1 4 q11EdgeS004G002082P06AtanH2 q11EdgeS004G002082P06AtanH1 q11EdgeS004G002082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1239fe763c6947d3 : q11EdgeS004G002082P06AtanH0 = N3.frac (8944560486193642011413830244811924157961996695949838164221333333477642921619590782497292623541343899221157695796959729122693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G002082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P06AtanH0_exact : hsum (-q11EdgeS004G002082P06AtanDown ^ 2) 0 6 = q11EdgeS004G002082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G002082P06AtanDown = N3.frac (-34503826529) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34503826529 : Int) * (-34503826529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1190514045143324187841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P06AtanDown ^ 2) = (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) := pow_two q11EdgeS004G002082P06AtanDown
  have hBridge8 : (q11EdgeS004G002082P06AtanDown ^ 2) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P06AtanDown ^ 2)) = N3.frac (-1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P06AtanH0 = N3.frac (8944560486193642011413830244811924157961996695949838164221333333477642921619590782497292623541343899221157695796959729122693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1239fe763c6947d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P06AtanH1 = N3.frac (2465608355878632602599323271972666628172524416532554846819187352757304496356779609019944484146487867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45d2d272de1506cd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1190514045143324187841 : Int) * (2465608355878632602599323271972666628172524416532554846819187352757304496356779609019944484146487867 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2935341377496251743929686178511986590433876203421307736901336935701088668763956894428525574333686704246795088610335425147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P06AtanDown ^ 2)) * q11EdgeS004G002082P06AtanH1) = N3.frac (-2935341377496251743929686178511986590433876203421307736901336935701088668763956894428525574333686704246795088610335425147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2935341377496251743929686178511986590433876203421307736901336935701088668763956894428525574333686704246795088610335425147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944560486193642011413830244811924157961996695949838164221333333477642921619590782497292623541343899221157695796959729122693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082P06AtanDown ^ 2)) * q11EdgeS004G002082P06AtanH1)) = N3.frac (8944560486193642011413830244811924157961996695949838164221333333477642921619590782497292623541343899221157695796959729122693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944560486193642011413830244811924157961996695949838164221333333477642921619590782497292623541343899221157695796959729122693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944560486193642011413830244811924157961996695949838164221333333477642921619590782497292623541343899221157695796959729122693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082P06AtanDown ^ 2)) * q11EdgeS004G002082P06AtanH1)) = q11EdgeS004G002082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P06AtanDown ^ 2) 0 5 q11EdgeS004G002082P06AtanH1 q11EdgeS004G002082P06AtanH0 q11EdgeS004G002082P06AtanH1_exact hBridge33
theorem q11EdgeS004G002082P06AtanP0_exact : (q11EdgeS004G002082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G002082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G002082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4fc55d9f7d176eb5 : q11EdgeS004G002082P06AtanP1 = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G002082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P06AtanP1_exact : (q11EdgeS004G002082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G002082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G002082P06AtanP1 = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4fc55d9f7d176eb5
  have hBridge2 : q11EdgeS004G002082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082P06AtanDown = N3.frac (-34503826529) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34503826529 : Int) * (-34503826529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1190514045143324187841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P06AtanDown ^ 2) = (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) := pow_two q11EdgeS004G002082P06AtanDown
  have hBridge10 : (q11EdgeS004G002082P06AtanDown ^ 2) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1190514045143324187841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1190514045143324187841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P06AtanP0 * (q11EdgeS004G002082P06AtanDown ^ 2)) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1190514045143324187841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1190514045143324187841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P06AtanP0 * (q11EdgeS004G002082P06AtanDown ^ 2)) = q11EdgeS004G002082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P06AtanDown ^ 2) 0 q11EdgeS004G002082P06AtanP0 q11EdgeS004G002082P06AtanP1 q11EdgeS004G002082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8871b202ec9a4550 : q11EdgeS004G002082P06AtanP2 = N3.frac (1417323691683520942246399276510282252241281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G002082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P06AtanP2_exact : (q11EdgeS004G002082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G002082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G002082P06AtanP2 = N3.frac (1417323691683520942246399276510282252241281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8871b202ec9a4550
  have hBridge2 : q11EdgeS004G002082P06AtanP1 = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4fc55d9f7d176eb5
  have hBridge3 : q11EdgeS004G002082P06AtanDown = N3.frac (-34503826529) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34503826529 : Int) * (-34503826529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1190514045143324187841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P06AtanDown ^ 2) = (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) := pow_two q11EdgeS004G002082P06AtanDown
  have hBridge10 : (q11EdgeS004G002082P06AtanDown ^ 2) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1190514045143324187841 : Int) * (1190514045143324187841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1417323691683520942246399276510282252241281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P06AtanP1 * (q11EdgeS004G002082P06AtanDown ^ 2)) = N3.frac (1417323691683520942246399276510282252241281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1417323691683520942246399276510282252241281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1417323691683520942246399276510282252241281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P06AtanP1 * (q11EdgeS004G002082P06AtanDown ^ 2)) = q11EdgeS004G002082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P06AtanDown ^ 2) 1 q11EdgeS004G002082P06AtanP1 q11EdgeS004G002082P06AtanP2 q11EdgeS004G002082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_966327749be31714 : q11EdgeS004G002082P06AtanP3 = N3.frac (1687343761463618143814320714414109850619923951779802901298464321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G002082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P06AtanP3_exact : (q11EdgeS004G002082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G002082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G002082P06AtanP3 = N3.frac (1687343761463618143814320714414109850619923951779802901298464321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_966327749be31714
  have hBridge2 : q11EdgeS004G002082P06AtanP2 = N3.frac (1417323691683520942246399276510282252241281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8871b202ec9a4550
  have hBridge3 : q11EdgeS004G002082P06AtanDown = N3.frac (-34503826529) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34503826529 : Int) * (-34503826529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1190514045143324187841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P06AtanDown ^ 2) = (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) := pow_two q11EdgeS004G002082P06AtanDown
  have hBridge10 : (q11EdgeS004G002082P06AtanDown ^ 2) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1417323691683520942246399276510282252241281 : Int) * (1190514045143324187841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1687343761463618143814320714414109850619923951779802901298464321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P06AtanP2 * (q11EdgeS004G002082P06AtanDown ^ 2)) = N3.frac (1687343761463618143814320714414109850619923951779802901298464321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1687343761463618143814320714414109850619923951779802901298464321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1687343761463618143814320714414109850619923951779802901298464321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P06AtanP2 * (q11EdgeS004G002082P06AtanDown ^ 2)) = q11EdgeS004G002082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P06AtanDown ^ 2) 2 q11EdgeS004G002082P06AtanP2 q11EdgeS004G002082P06AtanP3 q11EdgeS004G002082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_839369e59cf82cec : q11EdgeS004G002082P06AtanP4 = N3.frac (2008806447007404330948129786575971177634376617916816532089594008377546328147840520961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G002082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P06AtanP4_exact : (q11EdgeS004G002082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G002082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G002082P06AtanP4 = N3.frac (2008806447007404330948129786575971177634376617916816532089594008377546328147840520961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_839369e59cf82cec
  have hBridge2 : q11EdgeS004G002082P06AtanP3 = N3.frac (1687343761463618143814320714414109850619923951779802901298464321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_966327749be31714
  have hBridge3 : q11EdgeS004G002082P06AtanDown = N3.frac (-34503826529) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34503826529 : Int) * (-34503826529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1190514045143324187841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P06AtanDown ^ 2) = (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) := pow_two q11EdgeS004G002082P06AtanDown
  have hBridge10 : (q11EdgeS004G002082P06AtanDown ^ 2) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1687343761463618143814320714414109850619923951779802901298464321 : Int) * (1190514045143324187841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2008806447007404330948129786575971177634376617916816532089594008377546328147840520961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P06AtanP3 * (q11EdgeS004G002082P06AtanDown ^ 2)) = N3.frac (2008806447007404330948129786575971177634376617916816532089594008377546328147840520961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2008806447007404330948129786575971177634376617916816532089594008377546328147840520961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2008806447007404330948129786575971177634376617916816532089594008377546328147840520961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P06AtanP3 * (q11EdgeS004G002082P06AtanDown ^ 2)) = q11EdgeS004G002082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P06AtanDown ^ 2) 3 q11EdgeS004G002082P06AtanP3 q11EdgeS004G002082P06AtanP4 q11EdgeS004G002082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c334c327b2872338 : q11EdgeS004G002082P06AtanP5 = N3.frac (2391512289136773627534677708048192829647776971729840095546102964079259742196314554206328317689725661835201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G002082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P06AtanP5_exact : (q11EdgeS004G002082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G002082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G002082P06AtanP5 = N3.frac (2391512289136773627534677708048192829647776971729840095546102964079259742196314554206328317689725661835201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c334c327b2872338
  have hBridge2 : q11EdgeS004G002082P06AtanP4 = N3.frac (2008806447007404330948129786575971177634376617916816532089594008377546328147840520961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_839369e59cf82cec
  have hBridge3 : q11EdgeS004G002082P06AtanDown = N3.frac (-34503826529) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34503826529 : Int) * (-34503826529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1190514045143324187841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P06AtanDown ^ 2) = (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) := pow_two q11EdgeS004G002082P06AtanDown
  have hBridge10 : (q11EdgeS004G002082P06AtanDown ^ 2) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2008806447007404330948129786575971177634376617916816532089594008377546328147840520961 : Int) * (1190514045143324187841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2391512289136773627534677708048192829647776971729840095546102964079259742196314554206328317689725661835201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P06AtanP4 * (q11EdgeS004G002082P06AtanDown ^ 2)) = N3.frac (2391512289136773627534677708048192829647776971729840095546102964079259742196314554206328317689725661835201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2391512289136773627534677708048192829647776971729840095546102964079259742196314554206328317689725661835201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2391512289136773627534677708048192829647776971729840095546102964079259742196314554206328317689725661835201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P06AtanP4 * (q11EdgeS004G002082P06AtanDown ^ 2)) = q11EdgeS004G002082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P06AtanDown ^ 2) 4 q11EdgeS004G002082P06AtanP4 q11EdgeS004G002082P06AtanP5 q11EdgeS004G002082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a666d7c016514ba6 : q11EdgeS004G002082P06AtanP6 = N3.frac (2847128969350191486117931383113258218133665434468969879916059272311432264987014322923321511155830329087207029810671392909991041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G002082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P06AtanP6_exact : (q11EdgeS004G002082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G002082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G002082P06AtanP6 = N3.frac (2847128969350191486117931383113258218133665434468969879916059272311432264987014322923321511155830329087207029810671392909991041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a666d7c016514ba6
  have hBridge2 : q11EdgeS004G002082P06AtanP5 = N3.frac (2391512289136773627534677708048192829647776971729840095546102964079259742196314554206328317689725661835201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c334c327b2872338
  have hBridge3 : q11EdgeS004G002082P06AtanDown = N3.frac (-34503826529) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34503826529 : Int) * (-34503826529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1190514045143324187841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P06AtanDown ^ 2) = (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanDown) := pow_two q11EdgeS004G002082P06AtanDown
  have hBridge10 : (q11EdgeS004G002082P06AtanDown ^ 2) = N3.frac (1190514045143324187841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2391512289136773627534677708048192829647776971729840095546102964079259742196314554206328317689725661835201 : Int) * (1190514045143324187841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2847128969350191486117931383113258218133665434468969879916059272311432264987014322923321511155830329087207029810671392909991041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P06AtanP5 * (q11EdgeS004G002082P06AtanDown ^ 2)) = N3.frac (2847128969350191486117931383113258218133665434468969879916059272311432264987014322923321511155830329087207029810671392909991041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2847128969350191486117931383113258218133665434468969879916059272311432264987014322923321511155830329087207029810671392909991041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2847128969350191486117931383113258218133665434468969879916059272311432264987014322923321511155830329087207029810671392909991041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P06AtanP5 * (q11EdgeS004G002082P06AtanDown ^ 2)) = q11EdgeS004G002082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P06AtanDown ^ 2) 5 q11EdgeS004G002082P06AtanP5 q11EdgeS004G002082P06AtanP6 q11EdgeS004G002082P06AtanP5_exact hBridge19
def q11EdgeS004G002082P06AtanSeries : QI := ⟨((-4850307494195353468215091938240758786441006765313184279358075394350706862906108820817427683616974389299340156094984378689708710982143073747493421229402258345321 : Rat) / (45045 * 2 ^ 520)), ((-4850307494054734304085326738813618254537649083641432908498751063259379712648032736265400013337561867620857372279444662402195867964819229126875199887796099412631 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G002082P06AtanShifted : QI := ⟨((6373917059435695267773519731577475612610952330536956132488536455857959698425437355620422929933525718311369256780936581748963014834236282111433260799515363260090385522493663463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1274783411889821151262154385858788735750207081830411056240048813152617726015142000081671524208207185099659660936462610205497654373529051013155779458569640970250779332132907781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G002082P06AtanPositive : QI := ⟨((3357491183802278234732439339714290955635679480955974255337507652181905704821798330440049665331770285197675704263108008676548188718417368068264974937153347858446204614296294651 : Rat) / (859165191650390625 * 2 ^ 520)), ((16787455919024801662273173836254263699585852548341770027305045191296662382480401726826128191195885915837666019871326689040697045968758784994975606839654284648438125972284069657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G002082P06AtanValue : QI := ⟨((625907697997 : Rat) / 549755813888), ((312953848999 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_bf2c394d042375e8 : q11EdgeS004G002082P06AtanSeries.lo = N3.frac (-4850307494195353468215091938240758786441006765313184279358075394350706862906108820817427683616974389299340156094984378689708710982143073747493421229402258345321) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c0dde50efca12cc : q11EdgeS004G002082P06AtanSeries.hi = N3.frac (-4850307494054734304085326738813618254537649083641432908498751063259379712648032736265400013337561867620857372279444662402195867964819229126875199887796099412631) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P06AtanSeries_exact : atser q11EdgeS004G002082P06AtanRatio = q11EdgeS004G002082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G002082P06AtanRatio q11EdgeS004G002082P06AtanDown q11EdgeS004G002082P06AtanUp q11EdgeS004G002082P06AtanH0 q11EdgeS004G002082P06AtanP6 q11EdgeS004G002082P06AtanSeries
    q11EdgeS004G002082P06AtanDown_exact q11EdgeS004G002082P06AtanUp_exact q11EdgeS004G002082P06AtanH0_exact q11EdgeS004G002082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P06AtanDown = N3.frac (-34503826529) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G002082P06AtanUp = N3.frac (-1078244579) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G002082P06AtanH0 = N3.frac (8944560486193642011413830244811924157961996695949838164221333333477642921619590782497292623541343899221157695796959729122693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1239fe763c6947d3
  have hBridge7 : q11EdgeS004G002082P06AtanP6 = N3.frac (2847128969350191486117931383113258218133665434468969879916059272311432264987014322923321511155830329087207029810671392909991041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a666d7c016514ba6
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-34503826529 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34503826528 rfl
  have hBridge11 : q11EdgeS004G002082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-34503826529 : Int) * (8944560486193642011413830244811924157961996695949838164221333333477642921619590782497292623541343899221157695796959729122693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-308621563393773323464549436798444233377025128171524372903916699699397899667367104087253954094821831558259283342331650899248228629322597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanH0) = N3.frac (-308621563393773323464549436798444233377025128171524372903916699699397899667367104087253954094821831558259283342331650899248228629322597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G002082P06AtanDown) = N3.frac (34503826529) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-34503826529) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (34503826529 : Int) * (2847128969350191486117931383113258218133665434468969879916059272311432264987014322923321511155830329087207029810671392909991041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (98236844064149564889945816079264901518467634285840753969949670213115631734645502635784673589414907961781974269696737453989131389608126689 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G002082P06AtanDown) * q11EdgeS004G002082P06AtanP6) = N3.frac (98236844064149564889945816079264901518467634285840753969949670213115631734645502635784673589414907961781974269696737453989131389608126689) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (98236844064149564889945816079264901518467634285840753969949670213115631734645502635784673589414907961781974269696737453989131389608126689 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (98236844064149564889945816079264901518467634285840753969949670213115631734645502635784673589414907961781974269696737453989131389608126689 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G002082P06AtanDown) * q11EdgeS004G002082P06AtanP6) / (13 : Rat)) = N3.frac (98236844064149564889945816079264901518467634285840753969949670213115631734645502635784673589414907961781974269696737453989131389608126689) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-308621563393773323464549436798444233377025128171524372903916699699397899667367104087253954094821831558259283342331650899248228629322597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (98236844064149564889945816079264901518467634285840753969949670213115631734645502635784673589414907961781974269696737453989131389608126689 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4850307494195353468215091938240758786441006765313184279358075394350706862906108820817427683616974389299340156094984378689708710982143073747493421229402258345321 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanH0) - (((-q11EdgeS004G002082P06AtanDown) * q11EdgeS004G002082P06AtanP6) / (13 : Rat))) = N3.frac (-4850307494195353468215091938240758786441006765313184279358075394350706862906108820817427683616974389299340156094984378689708710982143073747493421229402258345321) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-308621563393773323464549436798444233377025128171524372903916699699397899667367104087253954094821831558259283342331650899248228629322597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (98236844064149564889945816079264901518467634285840753969949670213115631734645502635784673589414907961781974269696737453989131389608126689 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4850307494195353467534310608876202301753682259883878511835094688749830437894357606240536355695881056033352368120339066514559629293144683191348740699417940390551 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanH0) + (((-q11EdgeS004G002082P06AtanDown) * q11EdgeS004G002082P06AtanP6) / (13 : Rat))) = N3.frac (-4850307494195353467534310608876202301753682259883878511835094688749830437894357606240536355695881056033352368120339066514559629293144683191348740699417940390551) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1078244579 : Int) * 1099511627776 - (-34503826529 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G002082P06AtanUp - q11EdgeS004G002082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-4850307494195353467534310608876202301753682259883878511835094688749830437894357606240536355695881056033352368120339066514559629293144683191348740699417940390551 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4850307494054734304085326738813618254537649083641432908498751063259379712648032736265400013337561867620857372279444662402195867964819229126875199887796099412631 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanH0) + (((-q11EdgeS004G002082P06AtanDown) * q11EdgeS004G002082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G002082P06AtanUp - q11EdgeS004G002082P06AtanDown)) = N3.frac (-4850307494054734304085326738813618254537649083641432908498751063259379712648032736265400013337561867620857372279444662402195867964819229126875199887796099412631) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G002082P06AtanSeries.lo = N3.frac (-4850307494195353468215091938240758786441006765313184279358075394350706862906108820817427683616974389299340156094984378689708710982143073747493421229402258345321) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf2c394d042375e8
  have hBridge53 : q11EdgeS004G002082P06AtanSeries.hi = N3.frac (-4850307494054734304085326738813618254537649083641432908498751063259379712648032736265400013337561867620857372279444662402195867964819229126875199887796099412631) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c0dde50efca12cc
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-4850307494195353468215091938240758786441006765313184279358075394350706862906108820817427683616974389299340156094984378689708710982143073747493421229402258345321 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-4850307494195353468215091938240758786441006765313184279358075394350706862906108820817427683616974389299340156094984378689708710982143073747493421229402258345321 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanH0) - (((-q11EdgeS004G002082P06AtanDown) * q11EdgeS004G002082P06AtanP6) / (13 : Rat))) = q11EdgeS004G002082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-4850307494054734304085326738813618254537649083641432908498751063259379712648032736265400013337561867620857372279444662402195867964819229126875199887796099412631 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-4850307494054734304085326738813618254537649083641432908498751063259379712648032736265400013337561867620857372279444662402195867964819229126875199887796099412631 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G002082P06AtanDown * q11EdgeS004G002082P06AtanH0) + (((-q11EdgeS004G002082P06AtanDown) * q11EdgeS004G002082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G002082P06AtanUp - q11EdgeS004G002082P06AtanDown)) = q11EdgeS004G002082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_cb88f33fc4594e5f : q11EdgeS004G002082P06AtanShifted.lo = N3.frac (6373917059435695267773519731577475612610952330536956132488536455857959698425437355620422929933525718311369256780936581748963014834236282111433260799515363260090385522493663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e551d122c9ad6580 : q11EdgeS004G002082P06AtanShifted.hi = N3.frac (1274783411889821151262154385858788735750207081830411056240048813152617726015142000081671524208207185099659660936462610205497654373529051013155779458569640970250779332132907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P06AtanShifted_exact : atanS q11EdgeS004G002082P06AtanReduced = q11EdgeS004G002082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G002082P06AtanReduced q11EdgeS004G002082P06AtanRatio q11EdgeS004G002082P06AtanIndex q11EdgeS004G002082P06AtanSeries q11EdgeS004G002082P06AtanShifted
    q11EdgeS004G002082P06AtanIndex_exact q11EdgeS004G002082P06AtanRatio_exact q11EdgeS004G002082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G002082P06AtanSeries.lo = N3.frac (-4850307494195353468215091938240758786441006765313184279358075394350706862906108820817427683616974389299340156094984378689708710982143073747493421229402258345321) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf2c394d042375e8
  have hBridge9 : q11EdgeS004G002082P06AtanSeries.hi = N3.frac (-4850307494054734304085326738813618254537649083641432908498751063259379712648032736265400013337561867620857372279444662402195867964819229126875199887796099412631) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c0dde50efca12cc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-4850307494195353468215091938240758786441006765313184279358075394350706862906108820817427683616974389299340156094984378689708710982143073747493421229402258345321 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6373917059435695267773519731577475612610952330536956132488536455857959698425437355620422929933525718311369256780936581748963014834236282111433260799515363260090385522493663463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G002082P06AtanSeries.lo) = N3.frac (6373917059435695267773519731577475612610952330536956132488536455857959698425437355620422929933525718311369256780936581748963014834236282111433260799515363260090385522493663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-4850307494054734304085326738813618254537649083641432908498751063259379712648032736265400013337561867620857372279444662402195867964819229126875199887796099412631 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1274783411889821151262154385858788735750207081830411056240048813152617726015142000081671524208207185099659660936462610205497654373529051013155779458569640970250779332132907781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G002082P06AtanSeries.hi) = N3.frac (1274783411889821151262154385858788735750207081830411056240048813152617726015142000081671524208207185099659660936462610205497654373529051013155779458569640970250779332132907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G002082P06AtanShifted.lo = N3.frac (6373917059435695267773519731577475612610952330536956132488536455857959698425437355620422929933525718311369256780936581748963014834236282111433260799515363260090385522493663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb88f33fc4594e5f
  have hBridge21 : q11EdgeS004G002082P06AtanShifted.hi = N3.frac (1274783411889821151262154385858788735750207081830411056240048813152617726015142000081671524208207185099659660936462610205497654373529051013155779458569640970250779332132907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e551d122c9ad6580
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6373917059435695267773519731577475612610952330536956132488536455857959698425437355620422929933525718311369256780936581748963014834236282111433260799515363260090385522493663463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6373917059435695267773519731577475612610952330536956132488536455857959698425437355620422929933525718311369256780936581748963014834236282111433260799515363260090385522493663463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G002082P06AtanSeries.lo) = q11EdgeS004G002082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1274783411889821151262154385858788735750207081830411056240048813152617726015142000081671524208207185099659660936462610205497654373529051013155779458569640970250779332132907781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1274783411889821151262154385858788735750207081830411056240048813152617726015142000081671524208207185099659660936462610205497654373529051013155779458569640970250779332132907781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G002082P06AtanSeries.hi) = q11EdgeS004G002082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G002082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a48e923d18f92adb : q11EdgeS004G002082P06AtanPositive.lo = N3.frac (3357491183802278234732439339714290955635679480955974255337507652181905704821798330440049665331770285197675704263108008676548188718417368068264974937153347858446204614296294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_688273e1b2f98d54 : q11EdgeS004G002082P06AtanPositive.hi = N3.frac (16787455919024801662273173836254263699585852548341770027305045191296662382480401726826128191195885915837666019871326689040697045968758784994975606839654284648438125972284069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P06AtanPositive_exact : atanP q11EdgeS004G002082P06AtanMagnitude = q11EdgeS004G002082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G002082P06AtanMagnitude q11EdgeS004G002082P06AtanReduced q11EdgeS004G002082P06AtanShifted q11EdgeS004G002082P06AtanPositive
    q11EdgeS004G002082P06AtanReduced_exact q11EdgeS004G002082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P06AtanMagnitude = N3.frac (264898680197848801761) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (1 : Int) * 122218864070000000000 < (264898680197848801761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142679816127848801760 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G002082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G002082P06AtanShifted.lo = N3.frac (6373917059435695267773519731577475612610952330536956132488536455857959698425437355620422929933525718311369256780936581748963014834236282111433260799515363260090385522493663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb88f33fc4594e5f
  have hBridge24 : q11EdgeS004G002082P06AtanShifted.hi = N3.frac (1274783411889821151262154385858788735750207081830411056240048813152617726015142000081671524208207185099659660936462610205497654373529051013155779458569640970250779332132907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e551d122c9ad6580
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1274783411889821151262154385858788735750207081830411056240048813152617726015142000081671524208207185099659660936462610205497654373529051013155779458569640970250779332132907781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3357491183802278234732439339714290955635679480955974255337507652181905704821798330440049665331770285197675704263108008676548188718417368068264974937153347858446204614296294651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082P06AtanShifted.hi) = N3.frac (3357491183802278234732439339714290955635679480955974255337507652181905704821798330440049665331770285197675704263108008676548188718417368068264974937153347858446204614296294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6373917059435695267773519731577475612610952330536956132488536455857959698425437355620422929933525718311369256780936581748963014834236282111433260799515363260090385522493663463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16787455919024801662273173836254263699585852548341770027305045191296662382480401726826128191195885915837666019871326689040697045968758784994975606839654284648438125972284069657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082P06AtanShifted.lo) = N3.frac (16787455919024801662273173836254263699585852548341770027305045191296662382480401726826128191195885915837666019871326689040697045968758784994975606839654284648438125972284069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G002082P06AtanPositive.lo = N3.frac (3357491183802278234732439339714290955635679480955974255337507652181905704821798330440049665331770285197675704263108008676548188718417368068264974937153347858446204614296294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a48e923d18f92adb
  have hBridge46 : q11EdgeS004G002082P06AtanPositive.hi = N3.frac (16787455919024801662273173836254263699585852548341770027305045191296662382480401726826128191195885915837666019871326689040697045968758784994975606839654284648438125972284069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_688273e1b2f98d54
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3357491183802278234732439339714290955635679480955974255337507652181905704821798330440049665331770285197675704263108008676548188718417368068264974937153347858446204614296294651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3357491183802278234732439339714290955635679480955974255337507652181905704821798330440049665331770285197675704263108008676548188718417368068264974937153347858446204614296294651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082P06AtanShifted.hi) = q11EdgeS004G002082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16787455919024801662273173836254263699585852548341770027305045191296662382480401726826128191195885915837666019871326689040697045968758784994975606839654284648438125972284069657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16787455919024801662273173836254263699585852548341770027305045191296662382480401726826128191195885915837666019871326689040697045968758784994975606839654284648438125972284069657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082P06AtanShifted.lo) = q11EdgeS004G002082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G002082P06AtanValue_exact : atanI q11EdgeS004G002082P06AtanArgument = q11EdgeS004G002082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G002082P06AtanArgument q11EdgeS004G002082P06AtanMagnitude q11EdgeS004G002082P06AtanPositive q11EdgeS004G002082P06AtanValue
    q11EdgeS004G002082P06AtanMagnitude_exact q11EdgeS004G002082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P06AtanArgument = N3.frac (264898680197848801761) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (0 : Int) * 122218864070000000000 ≤ (264898680197848801761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264898680197848801761 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G002082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082P06AtanPositive.lo = N3.frac (3357491183802278234732439339714290955635679480955974255337507652181905704821798330440049665331770285197675704263108008676548188718417368068264974937153347858446204614296294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a48e923d18f92adb
  have hBridge10 : q11EdgeS004G002082P06AtanPositive.hi = N3.frac (16787455919024801662273173836254263699585852548341770027305045191296662382480401726826128191195885915837666019871326689040697045968758784994975606839654284648438125972284069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_688273e1b2f98d54
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1251815395994 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3357491183802278234732439339714290955635679480955974255337507652181905704821798330440049665331770285197675704263108008676548188718417368068264974937153347858446204614296294651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2057956099680109075981483293871208758621554298908345210074038604718176228976837754307445888579817137500758091140493697118019701791485000801151798443756695994081172486331826176 rfl
  have hInt13 : (3357491183802278234732439339714290955635679480955974255337507652181905704821798330440049665331770285197675704263108008676548188718417368068264974937153347858446204614296294651 : Int) * 1099511627776 < ((1251815395994 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 891041498973525134713399304000775317610418520371851858771458588799630708204133552186892137596589917676475722590025170854184124630703149800591872061512142405918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G002082P06AtanPositive.lo) = N3.frac (1251815395994) 1099511627776 := root129_rdn_cert (1251815395994 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1251815395996 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16787455919024801662273173836254263699585852548341770027305045191296662382480401726826128191195885915837666019871326689040697045968758784994975606839654284648438125972284069657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10289780667059356201979509428681981251394969302896470899061373521154381991286136312402707882060896862497845298592110795056151532533381302492118160748740743805000089241839992831 rfl
  have hInt17 : (16787455919024801662273173836254263699585852548341770027305045191296662382480401726826128191195885915837666019871326689040697045968758784994975606839654284648438125972284069657 : Int) * 1099511627776 ≤ (1251815395996 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4455207326208814851494903560677939129764894793504514445166112446434652694618720220068982248821138413388323770060483544804867599577559450516600191777603448194999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G002082P06AtanPositive.hi) = N3.frac (1251815395996) 1099511627776 := root129_rup_cert (1251815395996 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G002082P06AtanValue.lo = N3.frac (625907697997) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G002082P06AtanValue.hi = N3.frac (312953848999) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1251815395994 : Int) * 549755813888 = (625907697997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G002082P06AtanPositive.lo) = q11EdgeS004G002082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1251815395996 : Int) * 274877906944 = (312953848999 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G002082P06AtanPositive.hi) = q11EdgeS004G002082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G002082P06 : EV := ⟨⟨((-112820029431 : Rat) / 549755813888), ((-225640058859 : Rat) / 1099511627776)⟩, ⟨((678917027097 : Rat) / 2199023255552), ((678917027099 : Rat) / 2199023255552)⟩, ⟨((625907697997 : Rat) / 549755813888), ((312953848999 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G002082P06AtU_exact : edge q11EdgeS004G002082P06U q11EdgeS004G002082Y = q11EdgeS004G002082P06 := by
  refine q11Edge082_exact q11EdgeS004G002082P06U q11EdgeS004G002082Y q11EdgeS004G002082P06LogArgument q11EdgeS004G002082P06AtanArgument q11EdgeS004G002082P06LogValue q11EdgeS004G002082P06AtanValue q11EdgeS004G002082P06
    q11EdgeS004G002082P06LogArgument_exact q11EdgeS004G002082P06AtanArgument_exact q11EdgeS004G002082P06LogValue_exact q11EdgeS004G002082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P06U = N3.frac (264898680197848801761) (214242149019432445000) := rfl
  have hBridge5 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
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
  have hInt17 : 0 < (214242149019432445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214242149019432444999 rfl
  have hInt18 : (0 : Int) * 214242149019432445000 ≤ (264898680197848801761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264898680197848801761 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G002082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42848429803886489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42848429803886488 rfl
  have hInt22 : (0 : Int) * 42848429803886489 ≤ (24443772814000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24443772814000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G002082P06LogValue.lo = N3.frac (678917027097) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G002082P06LogValue.hi = N3.frac (678917027099) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (678917027097 : Int) * (2199023255552 : Int) = (678917027097 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P06LogValue.lo) = N3.frac (678917027097) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (678917027099 : Int) * (2199023255552 : Int) = (678917027099 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P06LogValue.hi) = N3.frac (678917027099) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G002082P06AtanValue.lo = N3.frac (625907697997) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G002082P06AtanValue.hi = N3.frac (312953848999) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((678917027097 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1520106228455 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1520106228455) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (94224693602633811943047036928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (264898680197848801761 : Int) * (-1520106228455 : Int) * (94224693602633811943047036928000 : Int) = (-80534826735651827049850934461851 : Int) * 214242149019432445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P06LogValue.lo) - (1 : Rat))) = N3.frac (-80534826735651827049850934461851) (94224693602633811943047036928000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (184032604692644163951263744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24443772814000000 : Int) * (625907697997 : Int) * (184032604692644163951263744 : Int) = (119527699784159303543421875 : Int) * 42848429803886489 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G002082Y * q11EdgeS004G002082P06AtanValue.lo) = N3.frac (119527699784159303543421875) (184032604692644163951263744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (94224693602633811943047036928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (184032604692644163951263744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (94224693602633811943047036928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-80534826735651827049850934461851 : Int) * 184032604692644163951263744 + (119527699784159303543421875 : Int) * 94224693602633811943047036928000) * (94224693602633811943047036928000 : Int) = (-19336644446162263635618934461851 : Int) * 94224693602633811943047036928000 * 184032604692644163951263744 := rfl
  have hBridge57 : ((q11EdgeS004G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P06AtanValue.lo)) = N3.frac (-19336644446162263635618934461851) (94224693602633811943047036928000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((678917027099 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1520106228453 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1520106228453) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (264898680197848801761 : Int) * (-1520106228453 : Int) * (471123468013169059715235184640000 : Int) = (-402674133677729337888858974705733 : Int) * 214242149019432445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P06LogValue.hi) - (1 : Rat))) = N3.frac (-402674133677729337888858974705733) (471123468013169059715235184640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (92016302346322081975631872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (24443772814000000 : Int) * (312953848999 : Int) * (92016302346322081975631872 : Int) = (59763849892175135259265625 : Int) * 42848429803886489 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G002082Y * q11EdgeS004G002082P06AtanValue.hi) = N3.frac (59763849892175135259265625) (92016302346322081975631872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (92016302346322081975631872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-402674133677729337888858974705733 : Int) * 92016302346322081975631872 + (59763849892175135259265625 : Int) * 471123468013169059715235184640000) * (471123468013169059715235184640000 : Int) = (-96683222229792645361418974705733 : Int) * 471123468013169059715235184640000 * 92016302346322081975631872 := rfl
  have hBridge77 : ((q11EdgeS004G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P06AtanValue.hi)) = N3.frac (-96683222229792645361418974705733) (471123468013169059715235184640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (94224693602633811943047036928000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-225640058862 : Int) * 94224693602633811943047036928000 ≤ (-19336644446162263635618934461851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26587678836345640672152071962624 rfl
  have hInt80 : (-19336644446162263635618934461851 : Int) * 1099511627776 < ((-225640058862 : Int)+1) * 94224693602633811943047036928000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67637014766288171270894964965375 rfl
  have hBridge81 : (rdn ((q11EdgeS004G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P06AtanValue.lo))) = N3.frac (-225640058862) 1099511627776 := root129_rdn_cert (-225640058862 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (471123468013169059715235184640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-225640058859 : Int)-1) * 471123468013169059715235184640000 < (-96683222229792645361418974705733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310734064989649193079106481160191 rfl
  have hInt84 : (-96683222229792645361418974705733 : Int) * 1099511627776 ≤ (-225640058859 : Int) * 471123468013169059715235184640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160389403023519866636128703479808 rfl
  have hBridge85 : (rup ((q11EdgeS004G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P06AtanValue.hi))) = N3.frac (-225640058859) 1099511627776 := root129_rup_cert (-225640058859 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G002082P06.g.lo = N3.frac (-112820029431) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-225640058862 : Int) * 549755813888 = (-112820029431 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P06AtanValue.lo))) = q11EdgeS004G002082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G002082P06.g.hi = N3.frac (-225640058859) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-225640058859 : Int) * 1099511627776 = (-225640058859 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P06AtanValue.hi))) = q11EdgeS004G002082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G002082P06.l.lo = N3.frac (678917027097) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (678917027097 : Int) * 2199023255552 = (678917027097 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P06LogValue.lo) = q11EdgeS004G002082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G002082P06.l.hi = N3.frac (678917027099) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (678917027099 : Int) * 2199023255552 = (678917027099 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P06LogValue.hi) = q11EdgeS004G002082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G002082P06.a.lo = N3.frac (625907697997) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (625907697997 : Int) * 549755813888 = (625907697997 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G002082P06AtanValue.lo = q11EdgeS004G002082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G002082P06.a.hi = N3.frac (312953848999) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (312953848999 : Int) * 274877906944 = (312953848999 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G002082P06AtanValue.hi = q11EdgeS004G002082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G002082P06_exact : edge (q11EdgeS004G002082X - pinnedEdge 6) q11EdgeS004G002082Y = q11EdgeS004G002082P06 := by
  rw [q11EdgeS004G002082P06U_exact]
  exact q11EdgeS004G002082P06AtU_exact

end Li2Lean.P0.Q11Data
end
