/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G003.Coordinates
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
def q11EdgeS000G003082P07U : Rat := ((800869256502955679987 : Rat) / 625004503997054830625)
def q11EdgeS000G003082P07LogArgument : Rat := ((641406328143444042017641537875185552320169 : Rat) / 390630630016604527751172944022647437890625)
def q11EdgeS000G003082P07AtanArgument : Rat := ((800869256502955679987 : Rat) / 3842151981250000000)
theorem q11EdgeS000G003082P07U_exact : q11EdgeS000G003082X - pinnedEdge 7 = q11EdgeS000G003082P07U := by
  have hBridge1 : q11EdgeS000G003082X = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625004503997054830625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031994587997138915521 : Int) * 32 - (36 : Int) * 5000036031976438645000) * (625004503997054830625 : Int) = (800869256502955679987 : Int) * 5000036031976438645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G003082X - pinnedEdge 7) = N3.frac (800869256502955679987) (625004503997054830625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G003082P07U = N3.frac (800869256502955679987) (625004503997054830625) := rfl
  have hInt9 : (625004503997054830625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625004503997054830625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (800869256502955679987 : Int) * 625004503997054830625 = (800869256502955679987 : Int) * 625004503997054830625 := rfl
  have hBridge12 : (q11EdgeS000G003082X - pinnedEdge 7) = q11EdgeS000G003082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G003082P07LogArgument_exact : q11EdgeS000G003082P07U ^ 2 + q11EdgeS000G003082Y ^ 2 = q11EdgeS000G003082P07LogArgument := by
  have hBridge1 : q11EdgeS000G003082P07U = N3.frac (800869256502955679987) (625004503997054830625) := rfl
  have hInt2 : (625004503997054830625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625004503997054830625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390630630016604527751172944022647437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (800869256502955679987 : Int) * (800869256502955679987 : Int) * (390630630016604527751172944022647437890625 : Int) = (641391566011597018717289975375185552320169 : Int) * 625004503997054830625 * 625004503997054830625 := rfl
  have hBridge6 : (q11EdgeS000G003082P07U * q11EdgeS000G003082P07U) = N3.frac (641391566011597018717289975375185552320169) (390630630016604527751172944022647437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P07U ^ 2) = (q11EdgeS000G003082P07U * q11EdgeS000G003082P07U) := pow_two q11EdgeS000G003082P07U
  have hBridge8 : (q11EdgeS000G003082P07U ^ 2) = N3.frac (641391566011597018717289975375185552320169) (390630630016604527751172944022647437890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt10 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000014412842507591043002736697977441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6147443170000000 : Int) * (6147443170000000 : Int) * (1000014412842507591043002736697977441 : Int) = (37791057528379648900000000000000 : Int) * 1000007206395287729 * 1000007206395287729 := rfl
  have hBridge14 : (q11EdgeS000G003082Y * q11EdgeS000G003082Y) = N3.frac (37791057528379648900000000000000) (1000014412842507591043002736697977441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G003082Y ^ 2) = (q11EdgeS000G003082Y * q11EdgeS000G003082Y) := pow_two q11EdgeS000G003082Y
  have hBridge16 : (q11EdgeS000G003082Y ^ 2) = N3.frac (37791057528379648900000000000000) (1000014412842507591043002736697977441) := hBridge15.trans hBridge14
  have hInt17 : (390630630016604527751172944022647437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000014412842507591043002736697977441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390630630016604527751172944022647437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((641391566011597018717289975375185552320169 : Int) * 1000014412842507591043002736697977441 + (37791057528379648900000000000000 : Int) * 390630630016604527751172944022647437890625) * (390630630016604527751172944022647437890625 : Int) = (641406328143444042017641537875185552320169 : Int) * 390630630016604527751172944022647437890625 * 1000014412842507591043002736697977441 := rfl
  have hBridge21 : ((q11EdgeS000G003082P07U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = N3.frac (641406328143444042017641537875185552320169) (390630630016604527751172944022647437890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G003082P07LogArgument = N3.frac (641406328143444042017641537875185552320169) (390630630016604527751172944022647437890625) := rfl
  have hInt23 : (390630630016604527751172944022647437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390630630016604527751172944022647437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641406328143444042017641537875185552320169 : Int) * 390630630016604527751172944022647437890625 = (641406328143444042017641537875185552320169 : Int) * 390630630016604527751172944022647437890625 := rfl
  have hBridge26 : ((q11EdgeS000G003082P07U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = q11EdgeS000G003082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G003082P07AtanArgument_exact : q11EdgeS000G003082P07U / q11EdgeS000G003082Y = q11EdgeS000G003082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G003082P07U = N3.frac (800869256502955679987) (625004503997054830625) := rfl
  have hBridge2 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt3 : (625004503997054830625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3842151981250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6147443170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (800869256502955679987 : Int) * 1000007206395287729 * (3842151981250000000 : Int) = (800869256502955679987 : Int) * 625004503997054830625 * (6147443170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G003082P07U / q11EdgeS000G003082Y) = N3.frac (800869256502955679987) (3842151981250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G003082P07AtanArgument = N3.frac (800869256502955679987) (3842151981250000000) := rfl
  have hInt10 : (3842151981250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3842151981250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800869256502955679987 : Int) * 3842151981250000000 = (800869256502955679987 : Int) * 3842151981250000000 := rfl
  have hBridge13 : (q11EdgeS000G003082P07U / q11EdgeS000G003082Y) = q11EdgeS000G003082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G003082P07LogK : Int := 1
def q11EdgeS000G003082P07LogDown : Rat := ((902686146107 : Rat) / 1099511627776)
def q11EdgeS000G003082P07LogUp : Rat := ((225671536527 : Rat) / 274877906944)
def q11EdgeS000G003082P07LogY : Rat := ((-196825481669 : Rat) / 2002197773883)
theorem q11EdgeS000G003082P07LogK_exact : logRed q11EdgeS000G003082P07LogArgument = q11EdgeS000G003082P07LogK := by
  have hBridge1 : q11EdgeS000G003082P07LogArgument = N3.frac (641406328143444042017641537875185552320169) (390630630016604527751172944022647437890625) := rfl
  have hInt2 : (390630630016604527751172944022647437890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-57590394055779765331575611604909777315821 : Int) * 641406328143444042017641537875185552320169 + (94562075652084852520151487640339883381750 : Int) * 390630630016604527751172944022647437890625 = 1 := rfl
  have hBridge4 : q11EdgeS000G003082P07LogArgument.num = (641406328143444042017641537875185552320169 : Int) ∧ q11EdgeS000G003082P07LogArgument.den = (390630630016604527751172944022647437890625 : Nat) := N3.canonical hInt2 (-57590394055779765331575611604909777315821) (94562075652084852520151487640339883381750) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 641406328143444042017641537875185552320169 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (641406328143444042017641537875185552320169 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 641406328143444042017641537875185552320169 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390630630016604527751172944022647437890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390630630016604527751172944022647437890625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390630630016604527751172944022647437890625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (390630630016604527751172944022647437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390630630016604527751172944022647437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641406328143444042017641537875185552320169 : Int) * 1 * (390630630016604527751172944022647437890625 : Int) = (641406328143444042017641537875185552320169 : Int) * 390630630016604527751172944022647437890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G003082P07LogArgument / pow2z (0 : Int)) = N3.frac (641406328143444042017641537875185552320169) (390630630016604527751172944022647437890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (390630630016604527751172944022647437890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390630630016604527751172944022647437890624 rfl
  have hInt41 : (4 : Int) * 390630630016604527751172944022647437890625 < (641406328143444042017641537875185552320169 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361696464363914015048232837534966905398006 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G003082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G003082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G003082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 641406328143444042017641537875185552320169 : Int) - (Nat.log2 390630630016604527751172944022647437890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G003082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G003082P07LogDown_exact : rdn (q11EdgeS000G003082P07LogArgument / pow2z q11EdgeS000G003082P07LogK) = q11EdgeS000G003082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G003082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G003082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P07LogArgument = N3.frac (641406328143444042017641537875185552320169) (390630630016604527751172944022647437890625) := rfl
  have hInt10 : (390630630016604527751172944022647437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781261260033209055502345888045294875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641406328143444042017641537875185552320169 : Int) * 1 * (781261260033209055502345888045294875781250 : Int) = (641406328143444042017641537875185552320169 : Int) * 390630630016604527751172944022647437890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P07LogArgument / pow2z q11EdgeS000G003082P07LogK) = N3.frac (641406328143444042017641537875185552320169) (781261260033209055502345888045294875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781261260033209055502345888045294875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902686146107 : Int) * 781261260033209055502345888045294875781250 ≤ (641406328143444042017641537875185552320169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 749089514319914040311508076214777434320394 rfl
  have hInt18 : (641406328143444042017641537875185552320169 : Int) * 1099511627776 < ((902686146107 : Int)+1) * 781261260033209055502345888045294875781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32171745713295015190837811830517441460855 rfl
  have hBridge19 : (rdn (q11EdgeS000G003082P07LogArgument / pow2z q11EdgeS000G003082P07LogK)) = N3.frac (902686146107) 1099511627776 := root129_rdn_cert (902686146107 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082P07LogDown = N3.frac (902686146107) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902686146107 : Int) * 1099511627776 = (902686146107 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G003082P07LogArgument / pow2z q11EdgeS000G003082P07LogK)) = q11EdgeS000G003082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082P07LogUp_exact : rup (q11EdgeS000G003082P07LogArgument / pow2z q11EdgeS000G003082P07LogK) = q11EdgeS000G003082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G003082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G003082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P07LogArgument = N3.frac (641406328143444042017641537875185552320169) (390630630016604527751172944022647437890625) := rfl
  have hInt10 : (390630630016604527751172944022647437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781261260033209055502345888045294875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641406328143444042017641537875185552320169 : Int) * 1 * (781261260033209055502345888045294875781250 : Int) = (641406328143444042017641537875185552320169 : Int) * 390630630016604527751172944022647437890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P07LogArgument / pow2z q11EdgeS000G003082P07LogK) = N3.frac (641406328143444042017641537875185552320169) (781261260033209055502345888045294875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781261260033209055502345888045294875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902686146108 : Int)-1) * 781261260033209055502345888045294875781250 < (641406328143444042017641537875185552320169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 749089514319914040311508076214777434320393 rfl
  have hInt18 : (641406328143444042017641537875185552320169 : Int) * 1099511627776 ≤ (902686146108 : Int) * 781261260033209055502345888045294875781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32171745713295015190837811830517441460856 rfl
  have hBridge19 : (rup (q11EdgeS000G003082P07LogArgument / pow2z q11EdgeS000G003082P07LogK)) = N3.frac (902686146108) 1099511627776 := root129_rup_cert (902686146108 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082P07LogUp = N3.frac (225671536527) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902686146108 : Int) * 274877906944 = (225671536527 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G003082P07LogArgument / pow2z q11EdgeS000G003082P07LogK)) = q11EdgeS000G003082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082P07LogY_exact : logCoordinate q11EdgeS000G003082P07LogDown = q11EdgeS000G003082P07LogY := by
  have hBridge1 : q11EdgeS000G003082P07LogDown = N3.frac (902686146107) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((902686146107 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-196825481669 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G003082P07LogDown - (1 : Rat)) = N3.frac (-196825481669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((902686146107 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2002197773883 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G003082P07LogDown + (1 : Rat)) = N3.frac (2002197773883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-196825481669 : Int) * 1099511627776 * (2002197773883 : Int) = (-196825481669 : Int) * 1099511627776 * (2002197773883 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G003082P07LogDown - (1 : Rat)) / (q11EdgeS000G003082P07LogDown + (1 : Rat))) = N3.frac (-196825481669) (2002197773883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G003082P07LogDown = ((q11EdgeS000G003082P07LogDown - (1 : Rat)) / (q11EdgeS000G003082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G003082P07LogDown = N3.frac (-196825481669) (2002197773883) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G003082P07LogY = N3.frac (-196825481669) (2002197773883) := rfl
  have hInt23 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-196825481669 : Int) * 2002197773883 = (-196825481669 : Int) * 2002197773883 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G003082P07LogDown = q11EdgeS000G003082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G003082P07LogH0 : Rat := ((133295071121960477042478258512400824879410823210127211498321257014656184955184635324535310379052034634178163309003147351518436 : Rat) / 132864579241228334975650163729278223325402535532158737296945536719946413930526666467024276189260128976713150949835517228655955)
def q11EdgeS000G003082P07LogH1 : Rat := ((11112258074847568690606178085321436091342271752838597570949520604743369380129706523378576506482753721 : Rat) / 33143263389401564859749907475855177702444050952038109539462606203847667724921257333685397908533979595)
def q11EdgeS000G003082P07LogH2 : Rat := ((1665027407493751307766618660908383380487292805951313652562042190916261240096 : Rat) / 8267635470435338273501280606853888017388597237020528333314682319716877700355)
def q11EdgeS000G003082P07LogH3 : Rat := ((59371363891628715308667705713989143248526972900205 : Rat) / 412474749205646970692209389632043654984199494211839)
def q11EdgeS000G003082P07LogH4 : Rat := ((1646126578343353831892764 : Rat) / 14698918394387482921958193)
def q11EdgeS000G003082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082P07LogP1 : Rat := ((38740270234233855025561 : Rat) / 4008795925742040796897689)
def q11EdgeS000G003082P07LogP2 : Rat := ((1500808537821465628527678923075528135963364721 : Rat) / 16070444774245985871125041154495207337046733540721)
def q11EdgeS000G003082P07LogP3 : Rat := ((58141728325048959714079346908545881664842871800411302054189020633481 : Rat) / 64423133535859778754555433300160166369261796652108012986867654439352293769)
def q11EdgeS000G003082P07LogP4 : Rat := ((2252426267197805625967628315945812424606678854182625064947015802189051473331922255667407841 : Rat) / 258259195242090115790259019292378008070992604821076178229578749640371436817568238963782321365199841)
def q11EdgeS000G003082P07LogP5 : Rat := ((87259602273929621084081259346314873955121545320735682472365389044997406498546104115284599175566871231771666823801 : Rat) / 1035308409671909103706364912176193947990149627523314836080095091324257770887220777665124230046182823195167409998718316067449)
def q11EdgeS000G003082P07LogP6 : Rat := ((3380460572623800510414744527953809276509690589040907984813694871759642501314073379409921068567051048887706649537233961739829558538177361 : Rat) / 4150340134579220879256300557618793161807329828019260956113761654218447658790123700933401594204246401213566916726863341314005511694133892081676225361)
theorem q11EdgeS000G003082P07LogH6_exact : hsum (q11EdgeS000G003082P07LogY ^ 2) 6 0 = q11EdgeS000G003082P07LogH6 := by
  have hBridge1 : q11EdgeS000G003082P07LogY = N3.frac (-196825481669) (2002197773883) := rfl
  have hInt2 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196825481669 : Int) * (-196825481669 : Int) * (4008795925742040796897689 : Int) = (38740270234233855025561 : Int) * 2002197773883 * 2002197773883 := rfl
  have hBridge6 : (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) = N3.frac (38740270234233855025561) (4008795925742040796897689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P07LogY ^ 2) = (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) := pow_two q11EdgeS000G003082P07LogY
  have hBridge8 : (q11EdgeS000G003082P07LogY ^ 2) = N3.frac (38740270234233855025561) (4008795925742040796897689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G003082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G003082P07LogH5_exact : hsum (q11EdgeS000G003082P07LogY ^ 2) 5 1 = q11EdgeS000G003082P07LogH5 := by
  have hBridge1 : q11EdgeS000G003082P07LogY = N3.frac (-196825481669) (2002197773883) := rfl
  have hInt2 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196825481669 : Int) * (-196825481669 : Int) * (4008795925742040796897689 : Int) = (38740270234233855025561 : Int) * 2002197773883 * 2002197773883 := rfl
  have hBridge6 : (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) = N3.frac (38740270234233855025561) (4008795925742040796897689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P07LogY ^ 2) = (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) := pow_two q11EdgeS000G003082P07LogY
  have hBridge8 : (q11EdgeS000G003082P07LogY ^ 2) = N3.frac (38740270234233855025561) (4008795925742040796897689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38740270234233855025561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4008795925742040796897689 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G003082P07LogY ^ 2) * q11EdgeS000G003082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082P07LogY ^ 2) * q11EdgeS000G003082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082P07LogY ^ 2) * q11EdgeS000G003082P07LogH6)) = q11EdgeS000G003082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P07LogY ^ 2) 5 0 q11EdgeS000G003082P07LogH6 q11EdgeS000G003082P07LogH5 q11EdgeS000G003082P07LogH6_exact hBridge32
theorem q11EdgeS000G003082P07LogH4_exact : hsum (q11EdgeS000G003082P07LogY ^ 2) 4 2 = q11EdgeS000G003082P07LogH4 := by
  have hBridge1 : q11EdgeS000G003082P07LogY = N3.frac (-196825481669) (2002197773883) := rfl
  have hInt2 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196825481669 : Int) * (-196825481669 : Int) * (4008795925742040796897689 : Int) = (38740270234233855025561 : Int) * 2002197773883 * 2002197773883 := rfl
  have hBridge6 : (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) = N3.frac (38740270234233855025561) (4008795925742040796897689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P07LogY ^ 2) = (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) := pow_two q11EdgeS000G003082P07LogY
  have hBridge8 : (q11EdgeS000G003082P07LogY ^ 2) = N3.frac (38740270234233855025561) (4008795925742040796897689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P07LogH4 = N3.frac (1646126578343353831892764) (14698918394387482921958193) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44096755183162448765874579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38740270234233855025561 : Int) * (1 : Int) * (44096755183162448765874579 : Int) = (38740270234233855025561 : Int) * 4008795925742040796897689 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G003082P07LogY ^ 2) * q11EdgeS000G003082P07LogH5) = N3.frac (38740270234233855025561) (44096755183162448765874579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44096755183162448765874579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14698918394387482921958193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44096755183162448765874579 + (38740270234233855025561 : Int) * 9) * (14698918394387482921958193 : Int) = (1646126578343353831892764 : Int) * 9 * 44096755183162448765874579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082P07LogY ^ 2) * q11EdgeS000G003082P07LogH5)) = N3.frac (1646126578343353831892764) (14698918394387482921958193) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14698918394387482921958193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14698918394387482921958193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1646126578343353831892764 : Int) * 14698918394387482921958193 = (1646126578343353831892764 : Int) * 14698918394387482921958193 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082P07LogY ^ 2) * q11EdgeS000G003082P07LogH5)) = q11EdgeS000G003082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P07LogY ^ 2) 4 1 q11EdgeS000G003082P07LogH5 q11EdgeS000G003082P07LogH4 q11EdgeS000G003082P07LogH5_exact hBridge32
theorem q11EdgeS000G003082P07LogH3_exact : hsum (q11EdgeS000G003082P07LogY ^ 2) 3 3 = q11EdgeS000G003082P07LogH3 := by
  have hBridge1 : q11EdgeS000G003082P07LogY = N3.frac (-196825481669) (2002197773883) := rfl
  have hInt2 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196825481669 : Int) * (-196825481669 : Int) * (4008795925742040796897689 : Int) = (38740270234233855025561 : Int) * 2002197773883 * 2002197773883 := rfl
  have hBridge6 : (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) = N3.frac (38740270234233855025561) (4008795925742040796897689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P07LogY ^ 2) = (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) := pow_two q11EdgeS000G003082P07LogY
  have hBridge8 : (q11EdgeS000G003082P07LogY ^ 2) = N3.frac (38740270234233855025561) (4008795925742040796897689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P07LogH3 = N3.frac (59371363891628715308667705713989143248526972900205) (412474749205646970692209389632043654984199494211839) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P07LogH4 = N3.frac (1646126578343353831892764) (14698918394387482921958193) := rfl
  have hInt19 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14698918394387482921958193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58924964172235281527458484233149093569171356315977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38740270234233855025561 : Int) * (1646126578343353831892764 : Int) * (58924964172235281527458484233149093569171356315977 : Int) = (63771388484776254458460211548578525622230940604 : Int) * 4008795925742040796897689 * 14698918394387482921958193 := rfl
  have hBridge23 : ((q11EdgeS000G003082P07LogY ^ 2) * q11EdgeS000G003082P07LogH4) = N3.frac (63771388484776254458460211548578525622230940604) (58924964172235281527458484233149093569171356315977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58924964172235281527458484233149093569171356315977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (412474749205646970692209389632043654984199494211839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58924964172235281527458484233149093569171356315977 + (63771388484776254458460211548578525622230940604 : Int) * 7) * (412474749205646970692209389632043654984199494211839 : Int) = (59371363891628715308667705713989143248526972900205 : Int) * 7 * 58924964172235281527458484233149093569171356315977 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082P07LogY ^ 2) * q11EdgeS000G003082P07LogH4)) = N3.frac (59371363891628715308667705713989143248526972900205) (412474749205646970692209389632043654984199494211839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (412474749205646970692209389632043654984199494211839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (412474749205646970692209389632043654984199494211839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59371363891628715308667705713989143248526972900205 : Int) * 412474749205646970692209389632043654984199494211839 = (59371363891628715308667705713989143248526972900205 : Int) * 412474749205646970692209389632043654984199494211839 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082P07LogY ^ 2) * q11EdgeS000G003082P07LogH4)) = q11EdgeS000G003082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P07LogY ^ 2) 3 2 q11EdgeS000G003082P07LogH4 q11EdgeS000G003082P07LogH3 q11EdgeS000G003082P07LogH4_exact hBridge32
theorem q11EdgeS000G003082P07LogH2_exact : hsum (q11EdgeS000G003082P07LogY ^ 2) 2 4 = q11EdgeS000G003082P07LogH2 := by
  have hBridge1 : q11EdgeS000G003082P07LogY = N3.frac (-196825481669) (2002197773883) := rfl
  have hInt2 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196825481669 : Int) * (-196825481669 : Int) * (4008795925742040796897689 : Int) = (38740270234233855025561 : Int) * 2002197773883 * 2002197773883 := rfl
  have hBridge6 : (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) = N3.frac (38740270234233855025561) (4008795925742040796897689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P07LogY ^ 2) = (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) := pow_two q11EdgeS000G003082P07LogY
  have hBridge8 : (q11EdgeS000G003082P07LogY ^ 2) = N3.frac (38740270234233855025561) (4008795925742040796897689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P07LogH2 = N3.frac (1665027407493751307766618660908383380487292805951313652562042190916261240096) (8267635470435338273501280606853888017388597237020528333314682319716877700355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P07LogH3 = N3.frac (59371363891628715308667705713989143248526972900205) (412474749205646970692209389632043654984199494211839) := rfl
  have hInt19 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (412474749205646970692209389632043654984199494211839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1653527094087067654700256121370777603477719447404105666662936463943375540071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38740270234233855025561 : Int) * (59371363891628715308667705713989143248526972900205 : Int) * (1653527094087067654700256121370777603477719447404105666662936463943375540071 : Int) = (2300062681336730613272507907521155401914671709441597179821145394577140005 : Int) * 4008795925742040796897689 * 412474749205646970692209389632043654984199494211839 := rfl
  have hBridge23 : ((q11EdgeS000G003082P07LogY ^ 2) * q11EdgeS000G003082P07LogH3) = N3.frac (2300062681336730613272507907521155401914671709441597179821145394577140005) (1653527094087067654700256121370777603477719447404105666662936463943375540071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1653527094087067654700256121370777603477719447404105666662936463943375540071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8267635470435338273501280606853888017388597237020528333314682319716877700355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1653527094087067654700256121370777603477719447404105666662936463943375540071 + (2300062681336730613272507907521155401914671709441597179821145394577140005 : Int) * 5) * (8267635470435338273501280606853888017388597237020528333314682319716877700355 : Int) = (1665027407493751307766618660908383380487292805951313652562042190916261240096 : Int) * 5 * 1653527094087067654700256121370777603477719447404105666662936463943375540071 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082P07LogY ^ 2) * q11EdgeS000G003082P07LogH3)) = N3.frac (1665027407493751307766618660908383380487292805951313652562042190916261240096) (8267635470435338273501280606853888017388597237020528333314682319716877700355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8267635470435338273501280606853888017388597237020528333314682319716877700355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8267635470435338273501280606853888017388597237020528333314682319716877700355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1665027407493751307766618660908383380487292805951313652562042190916261240096 : Int) * 8267635470435338273501280606853888017388597237020528333314682319716877700355 = (1665027407493751307766618660908383380487292805951313652562042190916261240096 : Int) * 8267635470435338273501280606853888017388597237020528333314682319716877700355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082P07LogY ^ 2) * q11EdgeS000G003082P07LogH3)) = q11EdgeS000G003082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P07LogY ^ 2) 2 3 q11EdgeS000G003082P07LogH3 q11EdgeS000G003082P07LogH2 q11EdgeS000G003082P07LogH3_exact hBridge32
theorem q11EdgeS000G003082P07LogH1_exact : hsum (q11EdgeS000G003082P07LogY ^ 2) 1 5 = q11EdgeS000G003082P07LogH1 := by
  have hBridge1 : q11EdgeS000G003082P07LogY = N3.frac (-196825481669) (2002197773883) := rfl
  have hInt2 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196825481669 : Int) * (-196825481669 : Int) * (4008795925742040796897689 : Int) = (38740270234233855025561 : Int) * 2002197773883 * 2002197773883 := rfl
  have hBridge6 : (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) = N3.frac (38740270234233855025561) (4008795925742040796897689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P07LogY ^ 2) = (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) := pow_two q11EdgeS000G003082P07LogY
  have hBridge8 : (q11EdgeS000G003082P07LogY ^ 2) = N3.frac (38740270234233855025561) (4008795925742040796897689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P07LogH1 = N3.frac (11112258074847568690606178085321436091342271752838597570949520604743369380129706523378576506482753721) (33143263389401564859749907475855177702444050952038109539462606203847667724921257333685397908533979595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P07LogH2 = N3.frac (1665027407493751307766618660908383380487292805951313652562042190916261240096) (8267635470435338273501280606853888017388597237020528333314682319716877700355) := rfl
  have hInt19 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8267635470435338273501280606853888017388597237020528333314682319716877700355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33143263389401564859749907475855177702444050952038109539462606203847667724921257333685397908533979595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38740270234233855025561 : Int) * (1665027407493751307766618660908383380487292805951313652562042190916261240096 : Int) * (33143263389401564859749907475855177702444050952038109539462606203847667724921257333685397908533979595 : Int) = (64503611713713737356208926703043523860921435492561057795318536794146805155954078816777203638093856 : Int) * 4008795925742040796897689 * 8267635470435338273501280606853888017388597237020528333314682319716877700355 := rfl
  have hBridge23 : ((q11EdgeS000G003082P07LogY ^ 2) * q11EdgeS000G003082P07LogH2) = N3.frac (64503611713713737356208926703043523860921435492561057795318536794146805155954078816777203638093856) (33143263389401564859749907475855177702444050952038109539462606203847667724921257333685397908533979595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33143263389401564859749907475855177702444050952038109539462606203847667724921257333685397908533979595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33143263389401564859749907475855177702444050952038109539462606203847667724921257333685397908533979595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33143263389401564859749907475855177702444050952038109539462606203847667724921257333685397908533979595 + (64503611713713737356208926703043523860921435492561057795318536794146805155954078816777203638093856 : Int) * 3) * (33143263389401564859749907475855177702444050952038109539462606203847667724921257333685397908533979595 : Int) = (11112258074847568690606178085321436091342271752838597570949520604743369380129706523378576506482753721 : Int) * 3 * 33143263389401564859749907475855177702444050952038109539462606203847667724921257333685397908533979595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082P07LogY ^ 2) * q11EdgeS000G003082P07LogH2)) = N3.frac (11112258074847568690606178085321436091342271752838597570949520604743369380129706523378576506482753721) (33143263389401564859749907475855177702444050952038109539462606203847667724921257333685397908533979595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33143263389401564859749907475855177702444050952038109539462606203847667724921257333685397908533979595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33143263389401564859749907475855177702444050952038109539462606203847667724921257333685397908533979595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11112258074847568690606178085321436091342271752838597570949520604743369380129706523378576506482753721 : Int) * 33143263389401564859749907475855177702444050952038109539462606203847667724921257333685397908533979595 = (11112258074847568690606178085321436091342271752838597570949520604743369380129706523378576506482753721 : Int) * 33143263389401564859749907475855177702444050952038109539462606203847667724921257333685397908533979595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082P07LogY ^ 2) * q11EdgeS000G003082P07LogH2)) = q11EdgeS000G003082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P07LogY ^ 2) 1 4 q11EdgeS000G003082P07LogH2 q11EdgeS000G003082P07LogH1 q11EdgeS000G003082P07LogH2_exact hBridge32
theorem q11EdgeS000G003082P07LogH0_exact : hsum (q11EdgeS000G003082P07LogY ^ 2) 0 6 = q11EdgeS000G003082P07LogH0 := by
  have hBridge1 : q11EdgeS000G003082P07LogY = N3.frac (-196825481669) (2002197773883) := rfl
  have hInt2 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196825481669 : Int) * (-196825481669 : Int) * (4008795925742040796897689 : Int) = (38740270234233855025561 : Int) * 2002197773883 * 2002197773883 := rfl
  have hBridge6 : (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) = N3.frac (38740270234233855025561) (4008795925742040796897689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P07LogY ^ 2) = (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) := pow_two q11EdgeS000G003082P07LogY
  have hBridge8 : (q11EdgeS000G003082P07LogY ^ 2) = N3.frac (38740270234233855025561) (4008795925742040796897689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P07LogH0 = N3.frac (133295071121960477042478258512400824879410823210127211498321257014656184955184635324535310379052034634178163309003147351518436) (132864579241228334975650163729278223325402535532158737296945536719946413930526666467024276189260128976713150949835517228655955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P07LogH1 = N3.frac (11112258074847568690606178085321436091342271752838597570949520604743369380129706523378576506482753721) (33143263389401564859749907475855177702444050952038109539462606203847667724921257333685397908533979595) := rfl
  have hInt19 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33143263389401564859749907475855177702444050952038109539462606203847667724921257333685397908533979595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132864579241228334975650163729278223325402535532158737296945536719946413930526666467024276189260128976713150949835517228655955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38740270234233855025561 : Int) * (11112258074847568690606178085321436091342271752838597570949520604743369380129706523378576506482753721 : Int) * (132864579241228334975650163729278223325402535532158737296945536719946413930526666467024276189260128976713150949835517228655955 : Int) = (430491880732142066828094783122601554008287677968474201375720294709771024657968857511034189791905657465012359167630122862481 : Int) * 4008795925742040796897689 * 33143263389401564859749907475855177702444050952038109539462606203847667724921257333685397908533979595 := rfl
  have hBridge23 : ((q11EdgeS000G003082P07LogY ^ 2) * q11EdgeS000G003082P07LogH1) = N3.frac (430491880732142066828094783122601554008287677968474201375720294709771024657968857511034189791905657465012359167630122862481) (132864579241228334975650163729278223325402535532158737296945536719946413930526666467024276189260128976713150949835517228655955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132864579241228334975650163729278223325402535532158737296945536719946413930526666467024276189260128976713150949835517228655955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (132864579241228334975650163729278223325402535532158737296945536719946413930526666467024276189260128976713150949835517228655955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 132864579241228334975650163729278223325402535532158737296945536719946413930526666467024276189260128976713150949835517228655955 + (430491880732142066828094783122601554008287677968474201375720294709771024657968857511034189791905657465012359167630122862481 : Int) * 1) * (132864579241228334975650163729278223325402535532158737296945536719946413930526666467024276189260128976713150949835517228655955 : Int) = (133295071121960477042478258512400824879410823210127211498321257014656184955184635324535310379052034634178163309003147351518436 : Int) * 1 * 132864579241228334975650163729278223325402535532158737296945536719946413930526666467024276189260128976713150949835517228655955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082P07LogY ^ 2) * q11EdgeS000G003082P07LogH1)) = N3.frac (133295071121960477042478258512400824879410823210127211498321257014656184955184635324535310379052034634178163309003147351518436) (132864579241228334975650163729278223325402535532158737296945536719946413930526666467024276189260128976713150949835517228655955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (132864579241228334975650163729278223325402535532158737296945536719946413930526666467024276189260128976713150949835517228655955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (132864579241228334975650163729278223325402535532158737296945536719946413930526666467024276189260128976713150949835517228655955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133295071121960477042478258512400824879410823210127211498321257014656184955184635324535310379052034634178163309003147351518436 : Int) * 132864579241228334975650163729278223325402535532158737296945536719946413930526666467024276189260128976713150949835517228655955 = (133295071121960477042478258512400824879410823210127211498321257014656184955184635324535310379052034634178163309003147351518436 : Int) * 132864579241228334975650163729278223325402535532158737296945536719946413930526666467024276189260128976713150949835517228655955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082P07LogY ^ 2) * q11EdgeS000G003082P07LogH1)) = q11EdgeS000G003082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P07LogY ^ 2) 0 5 q11EdgeS000G003082P07LogH1 q11EdgeS000G003082P07LogH0 q11EdgeS000G003082P07LogH1_exact hBridge32
theorem q11EdgeS000G003082P07LogP0_exact : (q11EdgeS000G003082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G003082P07LogP0 := by
  have hBridge1 : q11EdgeS000G003082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G003082P07LogP1_exact : (q11EdgeS000G003082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G003082P07LogP1 := by
  have hBridge1 : q11EdgeS000G003082P07LogP1 = N3.frac (38740270234233855025561) (4008795925742040796897689) := rfl
  have hBridge2 : q11EdgeS000G003082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082P07LogY = N3.frac (-196825481669) (2002197773883) := rfl
  have hInt4 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196825481669 : Int) * (-196825481669 : Int) * (4008795925742040796897689 : Int) = (38740270234233855025561 : Int) * 2002197773883 * 2002197773883 := rfl
  have hBridge8 : (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) = N3.frac (38740270234233855025561) (4008795925742040796897689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P07LogY ^ 2) = (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) := pow_two q11EdgeS000G003082P07LogY
  have hBridge10 : (q11EdgeS000G003082P07LogY ^ 2) = N3.frac (38740270234233855025561) (4008795925742040796897689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38740270234233855025561 : Int) * (4008795925742040796897689 : Int) = (38740270234233855025561 : Int) * 1 * 4008795925742040796897689 := rfl
  have hBridge15 : (q11EdgeS000G003082P07LogP0 * (q11EdgeS000G003082P07LogY ^ 2)) = N3.frac (38740270234233855025561) (4008795925742040796897689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38740270234233855025561 : Int) * 4008795925742040796897689 = (38740270234233855025561 : Int) * 4008795925742040796897689 := rfl
  have hBridge19 : (q11EdgeS000G003082P07LogP0 * (q11EdgeS000G003082P07LogY ^ 2)) = q11EdgeS000G003082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P07LogY ^ 2) 0 q11EdgeS000G003082P07LogP0 q11EdgeS000G003082P07LogP1 q11EdgeS000G003082P07LogP0_exact hBridge19
theorem q11EdgeS000G003082P07LogP2_exact : (q11EdgeS000G003082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G003082P07LogP2 := by
  have hBridge1 : q11EdgeS000G003082P07LogP2 = N3.frac (1500808537821465628527678923075528135963364721) (16070444774245985871125041154495207337046733540721) := rfl
  have hBridge2 : q11EdgeS000G003082P07LogP1 = N3.frac (38740270234233855025561) (4008795925742040796897689) := rfl
  have hBridge3 : q11EdgeS000G003082P07LogY = N3.frac (-196825481669) (2002197773883) := rfl
  have hInt4 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196825481669 : Int) * (-196825481669 : Int) * (4008795925742040796897689 : Int) = (38740270234233855025561 : Int) * 2002197773883 * 2002197773883 := rfl
  have hBridge8 : (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) = N3.frac (38740270234233855025561) (4008795925742040796897689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P07LogY ^ 2) = (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) := pow_two q11EdgeS000G003082P07LogY
  have hBridge10 : (q11EdgeS000G003082P07LogY ^ 2) = N3.frac (38740270234233855025561) (4008795925742040796897689) := hBridge9.trans hBridge8
  have hInt11 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16070444774245985871125041154495207337046733540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38740270234233855025561 : Int) * (38740270234233855025561 : Int) * (16070444774245985871125041154495207337046733540721 : Int) = (1500808537821465628527678923075528135963364721 : Int) * 4008795925742040796897689 * 4008795925742040796897689 := rfl
  have hBridge15 : (q11EdgeS000G003082P07LogP1 * (q11EdgeS000G003082P07LogY ^ 2)) = N3.frac (1500808537821465628527678923075528135963364721) (16070444774245985871125041154495207337046733540721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16070444774245985871125041154495207337046733540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16070444774245985871125041154495207337046733540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1500808537821465628527678923075528135963364721 : Int) * 16070444774245985871125041154495207337046733540721 = (1500808537821465628527678923075528135963364721 : Int) * 16070444774245985871125041154495207337046733540721 := rfl
  have hBridge19 : (q11EdgeS000G003082P07LogP1 * (q11EdgeS000G003082P07LogY ^ 2)) = q11EdgeS000G003082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P07LogY ^ 2) 1 q11EdgeS000G003082P07LogP1 q11EdgeS000G003082P07LogP2 q11EdgeS000G003082P07LogP1_exact hBridge19
theorem q11EdgeS000G003082P07LogP3_exact : (q11EdgeS000G003082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G003082P07LogP3 := by
  have hBridge1 : q11EdgeS000G003082P07LogP3 = N3.frac (58141728325048959714079346908545881664842871800411302054189020633481) (64423133535859778754555433300160166369261796652108012986867654439352293769) := rfl
  have hBridge2 : q11EdgeS000G003082P07LogP2 = N3.frac (1500808537821465628527678923075528135963364721) (16070444774245985871125041154495207337046733540721) := rfl
  have hBridge3 : q11EdgeS000G003082P07LogY = N3.frac (-196825481669) (2002197773883) := rfl
  have hInt4 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196825481669 : Int) * (-196825481669 : Int) * (4008795925742040796897689 : Int) = (38740270234233855025561 : Int) * 2002197773883 * 2002197773883 := rfl
  have hBridge8 : (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) = N3.frac (38740270234233855025561) (4008795925742040796897689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P07LogY ^ 2) = (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) := pow_two q11EdgeS000G003082P07LogY
  have hBridge10 : (q11EdgeS000G003082P07LogY ^ 2) = N3.frac (38740270234233855025561) (4008795925742040796897689) := hBridge9.trans hBridge8
  have hInt11 : (16070444774245985871125041154495207337046733540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64423133535859778754555433300160166369261796652108012986867654439352293769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1500808537821465628527678923075528135963364721 : Int) * (38740270234233855025561 : Int) * (64423133535859778754555433300160166369261796652108012986867654439352293769 : Int) = (58141728325048959714079346908545881664842871800411302054189020633481 : Int) * 16070444774245985871125041154495207337046733540721 * 4008795925742040796897689 := rfl
  have hBridge15 : (q11EdgeS000G003082P07LogP2 * (q11EdgeS000G003082P07LogY ^ 2)) = N3.frac (58141728325048959714079346908545881664842871800411302054189020633481) (64423133535859778754555433300160166369261796652108012986867654439352293769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64423133535859778754555433300160166369261796652108012986867654439352293769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64423133535859778754555433300160166369261796652108012986867654439352293769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58141728325048959714079346908545881664842871800411302054189020633481 : Int) * 64423133535859778754555433300160166369261796652108012986867654439352293769 = (58141728325048959714079346908545881664842871800411302054189020633481 : Int) * 64423133535859778754555433300160166369261796652108012986867654439352293769 := rfl
  have hBridge19 : (q11EdgeS000G003082P07LogP2 * (q11EdgeS000G003082P07LogY ^ 2)) = q11EdgeS000G003082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P07LogY ^ 2) 2 q11EdgeS000G003082P07LogP2 q11EdgeS000G003082P07LogP3 q11EdgeS000G003082P07LogP2_exact hBridge19
theorem q11EdgeS000G003082P07LogP4_exact : (q11EdgeS000G003082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G003082P07LogP4 := by
  have hBridge1 : q11EdgeS000G003082P07LogP4 = N3.frac (2252426267197805625967628315945812424606678854182625064947015802189051473331922255667407841) (258259195242090115790259019292378008070992604821076178229578749640371436817568238963782321365199841) := rfl
  have hBridge2 : q11EdgeS000G003082P07LogP3 = N3.frac (58141728325048959714079346908545881664842871800411302054189020633481) (64423133535859778754555433300160166369261796652108012986867654439352293769) := rfl
  have hBridge3 : q11EdgeS000G003082P07LogY = N3.frac (-196825481669) (2002197773883) := rfl
  have hInt4 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196825481669 : Int) * (-196825481669 : Int) * (4008795925742040796897689 : Int) = (38740270234233855025561 : Int) * 2002197773883 * 2002197773883 := rfl
  have hBridge8 : (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) = N3.frac (38740270234233855025561) (4008795925742040796897689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P07LogY ^ 2) = (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) := pow_two q11EdgeS000G003082P07LogY
  have hBridge10 : (q11EdgeS000G003082P07LogY ^ 2) = N3.frac (38740270234233855025561) (4008795925742040796897689) := hBridge9.trans hBridge8
  have hInt11 : (64423133535859778754555433300160166369261796652108012986867654439352293769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (258259195242090115790259019292378008070992604821076178229578749640371436817568238963782321365199841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58141728325048959714079346908545881664842871800411302054189020633481 : Int) * (38740270234233855025561 : Int) * (258259195242090115790259019292378008070992604821076178229578749640371436817568238963782321365199841 : Int) = (2252426267197805625967628315945812424606678854182625064947015802189051473331922255667407841 : Int) * 64423133535859778754555433300160166369261796652108012986867654439352293769 * 4008795925742040796897689 := rfl
  have hBridge15 : (q11EdgeS000G003082P07LogP3 * (q11EdgeS000G003082P07LogY ^ 2)) = N3.frac (2252426267197805625967628315945812424606678854182625064947015802189051473331922255667407841) (258259195242090115790259019292378008070992604821076178229578749640371436817568238963782321365199841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (258259195242090115790259019292378008070992604821076178229578749640371436817568238963782321365199841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (258259195242090115790259019292378008070992604821076178229578749640371436817568238963782321365199841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2252426267197805625967628315945812424606678854182625064947015802189051473331922255667407841 : Int) * 258259195242090115790259019292378008070992604821076178229578749640371436817568238963782321365199841 = (2252426267197805625967628315945812424606678854182625064947015802189051473331922255667407841 : Int) * 258259195242090115790259019292378008070992604821076178229578749640371436817568238963782321365199841 := rfl
  have hBridge19 : (q11EdgeS000G003082P07LogP3 * (q11EdgeS000G003082P07LogY ^ 2)) = q11EdgeS000G003082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P07LogY ^ 2) 3 q11EdgeS000G003082P07LogP3 q11EdgeS000G003082P07LogP4 q11EdgeS000G003082P07LogP3_exact hBridge19
theorem q11EdgeS000G003082P07LogP5_exact : (q11EdgeS000G003082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G003082P07LogP5 := by
  have hBridge1 : q11EdgeS000G003082P07LogP5 = N3.frac (87259602273929621084081259346314873955121545320735682472365389044997406498546104115284599175566871231771666823801) (1035308409671909103706364912176193947990149627523314836080095091324257770887220777665124230046182823195167409998718316067449) := rfl
  have hBridge2 : q11EdgeS000G003082P07LogP4 = N3.frac (2252426267197805625967628315945812424606678854182625064947015802189051473331922255667407841) (258259195242090115790259019292378008070992604821076178229578749640371436817568238963782321365199841) := rfl
  have hBridge3 : q11EdgeS000G003082P07LogY = N3.frac (-196825481669) (2002197773883) := rfl
  have hInt4 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196825481669 : Int) * (-196825481669 : Int) * (4008795925742040796897689 : Int) = (38740270234233855025561 : Int) * 2002197773883 * 2002197773883 := rfl
  have hBridge8 : (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) = N3.frac (38740270234233855025561) (4008795925742040796897689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P07LogY ^ 2) = (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) := pow_two q11EdgeS000G003082P07LogY
  have hBridge10 : (q11EdgeS000G003082P07LogY ^ 2) = N3.frac (38740270234233855025561) (4008795925742040796897689) := hBridge9.trans hBridge8
  have hInt11 : (258259195242090115790259019292378008070992604821076178229578749640371436817568238963782321365199841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1035308409671909103706364912176193947990149627523314836080095091324257770887220777665124230046182823195167409998718316067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2252426267197805625967628315945812424606678854182625064947015802189051473331922255667407841 : Int) * (38740270234233855025561 : Int) * (1035308409671909103706364912176193947990149627523314836080095091324257770887220777665124230046182823195167409998718316067449 : Int) = (87259602273929621084081259346314873955121545320735682472365389044997406498546104115284599175566871231771666823801 : Int) * 258259195242090115790259019292378008070992604821076178229578749640371436817568238963782321365199841 * 4008795925742040796897689 := rfl
  have hBridge15 : (q11EdgeS000G003082P07LogP4 * (q11EdgeS000G003082P07LogY ^ 2)) = N3.frac (87259602273929621084081259346314873955121545320735682472365389044997406498546104115284599175566871231771666823801) (1035308409671909103706364912176193947990149627523314836080095091324257770887220777665124230046182823195167409998718316067449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1035308409671909103706364912176193947990149627523314836080095091324257770887220777665124230046182823195167409998718316067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1035308409671909103706364912176193947990149627523314836080095091324257770887220777665124230046182823195167409998718316067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87259602273929621084081259346314873955121545320735682472365389044997406498546104115284599175566871231771666823801 : Int) * 1035308409671909103706364912176193947990149627523314836080095091324257770887220777665124230046182823195167409998718316067449 = (87259602273929621084081259346314873955121545320735682472365389044997406498546104115284599175566871231771666823801 : Int) * 1035308409671909103706364912176193947990149627523314836080095091324257770887220777665124230046182823195167409998718316067449 := rfl
  have hBridge19 : (q11EdgeS000G003082P07LogP4 * (q11EdgeS000G003082P07LogY ^ 2)) = q11EdgeS000G003082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P07LogY ^ 2) 4 q11EdgeS000G003082P07LogP4 q11EdgeS000G003082P07LogP5 q11EdgeS000G003082P07LogP4_exact hBridge19
theorem q11EdgeS000G003082P07LogP6_exact : (q11EdgeS000G003082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G003082P07LogP6 := by
  have hBridge1 : q11EdgeS000G003082P07LogP6 = N3.frac (3380460572623800510414744527953809276509690589040907984813694871759642501314073379409921068567051048887706649537233961739829558538177361) (4150340134579220879256300557618793161807329828019260956113761654218447658790123700933401594204246401213566916726863341314005511694133892081676225361) := rfl
  have hBridge2 : q11EdgeS000G003082P07LogP5 = N3.frac (87259602273929621084081259346314873955121545320735682472365389044997406498546104115284599175566871231771666823801) (1035308409671909103706364912176193947990149627523314836080095091324257770887220777665124230046182823195167409998718316067449) := rfl
  have hBridge3 : q11EdgeS000G003082P07LogY = N3.frac (-196825481669) (2002197773883) := rfl
  have hInt4 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196825481669 : Int) * (-196825481669 : Int) * (4008795925742040796897689 : Int) = (38740270234233855025561 : Int) * 2002197773883 * 2002197773883 := rfl
  have hBridge8 : (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) = N3.frac (38740270234233855025561) (4008795925742040796897689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P07LogY ^ 2) = (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) := pow_two q11EdgeS000G003082P07LogY
  have hBridge10 : (q11EdgeS000G003082P07LogY ^ 2) = N3.frac (38740270234233855025561) (4008795925742040796897689) := hBridge9.trans hBridge8
  have hInt11 : (1035308409671909103706364912176193947990149627523314836080095091324257770887220777665124230046182823195167409998718316067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4150340134579220879256300557618793161807329828019260956113761654218447658790123700933401594204246401213566916726863341314005511694133892081676225361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87259602273929621084081259346314873955121545320735682472365389044997406498546104115284599175566871231771666823801 : Int) * (38740270234233855025561 : Int) * (4150340134579220879256300557618793161807329828019260956113761654218447658790123700933401594204246401213566916726863341314005511694133892081676225361 : Int) = (3380460572623800510414744527953809276509690589040907984813694871759642501314073379409921068567051048887706649537233961739829558538177361 : Int) * 1035308409671909103706364912176193947990149627523314836080095091324257770887220777665124230046182823195167409998718316067449 * 4008795925742040796897689 := rfl
  have hBridge15 : (q11EdgeS000G003082P07LogP5 * (q11EdgeS000G003082P07LogY ^ 2)) = N3.frac (3380460572623800510414744527953809276509690589040907984813694871759642501314073379409921068567051048887706649537233961739829558538177361) (4150340134579220879256300557618793161807329828019260956113761654218447658790123700933401594204246401213566916726863341314005511694133892081676225361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4150340134579220879256300557618793161807329828019260956113761654218447658790123700933401594204246401213566916726863341314005511694133892081676225361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4150340134579220879256300557618793161807329828019260956113761654218447658790123700933401594204246401213566916726863341314005511694133892081676225361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3380460572623800510414744527953809276509690589040907984813694871759642501314073379409921068567051048887706649537233961739829558538177361 : Int) * 4150340134579220879256300557618793161807329828019260956113761654218447658790123700933401594204246401213566916726863341314005511694133892081676225361 = (3380460572623800510414744527953809276509690589040907984813694871759642501314073379409921068567051048887706649537233961739829558538177361 : Int) * 4150340134579220879256300557618793161807329828019260956113761654218447658790123700933401594204246401213566916726863341314005511694133892081676225361 := rfl
  have hBridge19 : (q11EdgeS000G003082P07LogP5 * (q11EdgeS000G003082P07LogY ^ 2)) = q11EdgeS000G003082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P07LogY ^ 2) 5 q11EdgeS000G003082P07LogP5 q11EdgeS000G003082P07LogP6 q11EdgeS000G003082P07LogP5_exact hBridge19
def q11EdgeS000G003082P07LogPositive : QI := ⟨((136312151999 : Rat) / 274877906944), ((272624303999 : Rat) / 549755813888)⟩
theorem q11EdgeS000G003082P07LogPositive_exact : logPos q11EdgeS000G003082P07LogArgument q11EdgeS000G003082P07LogK = q11EdgeS000G003082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G003082P07LogArgument q11EdgeS000G003082P07LogK q11EdgeS000G003082P07LogDown q11EdgeS000G003082P07LogUp q11EdgeS000G003082P07LogY q11EdgeS000G003082P07LogH0 q11EdgeS000G003082P07LogP6 q11EdgeS000G003082P07LogPositive
    q11EdgeS000G003082P07LogDown_exact q11EdgeS000G003082P07LogUp_exact q11EdgeS000G003082P07LogY_exact q11EdgeS000G003082P07LogH0_exact q11EdgeS000G003082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P07LogDown = N3.frac (902686146107) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G003082P07LogUp = N3.frac (225671536527) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G003082P07LogY = N3.frac (-196825481669) (2002197773883) := rfl
  have hBridge7 : q11EdgeS000G003082P07LogH0 = N3.frac (133295071121960477042478258512400824879410823210127211498321257014656184955184635324535310379052034634178163309003147351518436) (132864579241228334975650163729278223325402535532158737296945536719946413930526666467024276189260128976713150949835517228655955) := rfl
  have hBridge8 : q11EdgeS000G003082P07LogP6 = N3.frac (3380460572623800510414744527953809276509690589040907984813694871759642501314073379409921068567051048887706649537233961739829558538177361) (4150340134579220879256300557618793161807329828019260956113761654218447658790123700933401594204246401213566916726863341314005511694133892081676225361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (902686146107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902686146106 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G003082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2002197773883 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2002197773882 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-196825481669 : Int) * 1 < (0 : Int) * 2002197773883 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196825481668 rfl
  have hBridge16 : q11EdgeS000G003082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G003082P07LogY) = N3.frac (196825481669) (2002197773883) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-196825481669) (2002197773883))
  have hInt18 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (132864579241228334975650163729278223325402535532158737296945536719946413930526666467024276189260128976713150949835517228655955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (266021164784688825542749386829345328212470282167372032573332558356169343574749351818044830213455992629984533578011219600222846597091423265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-196825481669 : Int) * (133295071121960477042478258512400824879410823210127211498321257014656184955184635324535310379052034634178163309003147351518436 : Int) * (266021164784688825542749386829345328212470282167372032573332558356169343574749351818044830213455992629984533578011219600222846597091423265 : Int) = (-26235866577683483137466799805163591766482954119265093201920916596811248596234167026579774598955331684486587203256287361699597824233549684 : Int) * 2002197773883 * 132864579241228334975650163729278223325402535532158737296945536719946413930526666467024276189260128976713150949835517228655955 := rfl
  have hBridge22 : (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogH0) = N3.frac (-26235866577683483137466799805163591766482954119265093201920916596811248596234167026579774598955331684486587203256287361699597824233549684) (266021164784688825542749386829345328212470282167372032573332558356169343574749351818044830213455992629984533578011219600222846597091423265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (266021164784688825542749386829345328212470282167372032573332558356169343574749351818044830213455992629984533578011219600222846597091423265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (266021164784688825542749386829345328212470282167372032573332558356169343574749351818044830213455992629984533578011219600222846597091423265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-26235866577683483137466799805163591766482954119265093201920916596811248596234167026579774598955331684486587203256287361699597824233549684 : Int) * (266021164784688825542749386829345328212470282167372032573332558356169343574749351818044830213455992629984533578011219600222846597091423265 : Int) = (-52471733155366966274933599610327183532965908238530186403841833193622497192468334053159549197910663368973174406512574723399195648467099368 : Int) * 1 * 266021164784688825542749386829345328212470282167372032573332558356169343574749351818044830213455992629984533578011219600222846597091423265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogH0)) = N3.frac (-52471733155366966274933599610327183532965908238530186403841833193622497192468334053159549197910663368973174406512574723399195648467099368) (266021164784688825542749386829345328212470282167372032573332558356169343574749351818044830213455992629984533578011219600222846597091423265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4150340134579220879256300557618793161807329828019260956113761654218447658790123700933401594204246401213566916726863341314005511694133892081676225361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8309801778311786675355518909066319243895658798612509525577831742977423498621538831115053921154585459335417750328581818724061059603987202715674699232960428046763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196825481669 : Int) * (3380460572623800510414744527953809276509690589040907984813694871759642501314073379409921068567051048887706649537233961739829558538177361 : Int) * (8309801778311786675355518909066319243895658798612509525577831742977423498621538831115053921154585459335417750328581818724061059603987202715674699232960428046763 : Int) = (665360780469743090595750142674090545832380257334133046856063630361686820916386458350768301317980998320234527987940250469387070121240390604176295509 : Int) * 2002197773883 * 4150340134579220879256300557618793161807329828019260956113761654218447658790123700933401594204246401213566916726863341314005511694133892081676225361 := rfl
  have hBridge32 : ((-q11EdgeS000G003082P07LogY) * q11EdgeS000G003082P07LogP6) = N3.frac (665360780469743090595750142674090545832380257334133046856063630361686820916386458350768301317980998320234527987940250469387070121240390604176295509) (8309801778311786675355518909066319243895658798612509525577831742977423498621538831115053921154585459335417750328581818724061059603987202715674699232960428046763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2002197773883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-196825481669 : Int) * (-196825481669 : Int) * (4008795925742040796897689 : Int) = (38740270234233855025561 : Int) * 2002197773883 * 2002197773883 := rfl
  have hBridge37 : (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) = N3.frac (38740270234233855025561) (4008795925742040796897689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G003082P07LogY ^ 2) = (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogY) := pow_two q11EdgeS000G003082P07LogY
  have hBridge39 : (q11EdgeS000G003082P07LogY ^ 2) = N3.frac (38740270234233855025561) (4008795925742040796897689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4008795925742040796897689 - (38740270234233855025561 : Int) * 1) * (4008795925742040796897689 : Int) = (3970055655507806941872128 : Int) * 1 * 4008795925742040796897689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G003082P07LogY ^ 2)) = N3.frac (3970055655507806941872128) (4008795925742040796897689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8309801778311786675355518909066319243895658798612509525577831742977423498621538831115053921154585459335417750328581818724061059603987202715674699232960428046763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4008795925742040796897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8229497374583595766939285012727628055450372695794336172862663243742414082508342594952214075538121744168070283900307258503452194666279119959710801123875567435776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3970055655507806941872128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (665360780469743090595750142674090545832380257334133046856063630361686820916386458350768301317980998320234527987940250469387070121240390604176295509 : Int) * 4008795925742040796897689 * (8229497374583595766939285012727628055450372695794336172862663243742414082508342594952214075538121744168070283900307258503452194666279119959710801123875567435776 : Int) = (665360780469743090595750142674090545832380257334133046856063630361686820916386458350768301317980998320234527987940250469387070121240390604176295509 : Int) * 8309801778311786675355518909066319243895658798612509525577831742977423498621538831115053921154585459335417750328581818724061059603987202715674699232960428046763 * (3970055655507806941872128 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G003082P07LogY) * q11EdgeS000G003082P07LogP6) / ((1 : Rat) - (q11EdgeS000G003082P07LogY ^ 2))) = N3.frac (665360780469743090595750142674090545832380257334133046856063630361686820916386458350768301317980998320234527987940250469387070121240390604176295509) (8229497374583595766939285012727628055450372695794336172862663243742414082508342594952214075538121744168070283900307258503452194666279119959710801123875567435776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8229497374583595766939285012727628055450372695794336172862663243742414082508342594952214075538121744168070283900307258503452194666279119959710801123875567435776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4114748687291797883469642506363814027725186347897168086431331621871207041254171297476107037769060872084035141950153629251726097333139559979855400561937783717888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (665360780469743090595750142674090545832380257334133046856063630361686820916386458350768301317980998320234527987940250469387070121240390604176295509 : Int) * (4114748687291797883469642506363814027725186347897168086431331621871207041254171297476107037769060872084035141950153629251726097333139559979855400561937783717888 : Int) = (665360780469743090595750142674090545832380257334133046856063630361686820916386458350768301317980998320234527987940250469387070121240390604176295509 : Int) * 1 * 8229497374583595766939285012727628055450372695794336172862663243742414082508342594952214075538121744168070283900307258503452194666279119959710801123875567435776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G003082P07LogY) * q11EdgeS000G003082P07LogP6) / ((1 : Rat) - (q11EdgeS000G003082P07LogY ^ 2)))) = N3.frac (665360780469743090595750142674090545832380257334133046856063630361686820916386458350768301317980998320234527987940250469387070121240390604176295509) (4114748687291797883469642506363814027725186347897168086431331621871207041254171297476107037769060872084035141950153629251726097333139559979855400561937783717888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G003082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G003082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G003082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G003082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((225671536527 : Int) * 1099511627776 - (902686146107 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G003082P07LogUp - q11EdgeS000G003082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902686146107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (902686146107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (902686146107 : Int) = (1 : Int) * 1099511627776 * (902686146107 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G003082P07LogUp - q11EdgeS000G003082P07LogDown) / q11EdgeS000G003082P07LogDown) = N3.frac (1) (902686146107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (266021164784688825542749386829345328212470282167372032573332558356169343574749351818044830213455992629984533578011219600222846597091423265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4114748687291797883469642506363814027725186347897168086431331621871207041254171297476107037769060872084035141950153629251726097333139559979855400561937783717888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1584178244607342185135812364950068400674196743940409713276062674420414710882855949528301209541088435752353529650809147261914547473258730592244329216346046731386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-52471733155366966274933599610327183532965908238530186403841833193622497192468334053159549197910663368973174406512574723399195648467099368 : Int) * 4114748687291797883469642506363814027725186347897168086431331621871207041254171297476107037769060872084035141950153629251726097333139559979855400561937783717888 - (665360780469743090595750142674090545832380257334133046856063630361686820916386458350768301317980998320234527987940250469387070121240390604176295509 : Int) * 266021164784688825542749386829345328212470282167372032573332558356169343574749351818044830213455992629984533578011219600222846597091423265) * (1584178244607342185135812364950068400674196743940409713276062674420414710882855949528301209541088435752353529650809147261914547473258730592244329216346046731386880 : Int) = (-312473551451897856513008350768379327522337293406991874190438022488122491423803255911679568431650118691563299897499744000766629802092412061775590767952749462193621 : Int) * 266021164784688825542749386829345328212470282167372032573332558356169343574749351818044830213455992629984533578011219600222846597091423265 * 4114748687291797883469642506363814027725186347897168086431331621871207041254171297476107037769060872084035141950153629251726097333139559979855400561937783717888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P07LogY) * q11EdgeS000G003082P07LogP6) / ((1 : Rat) - (q11EdgeS000G003082P07LogY ^ 2))))) = N3.frac (-312473551451897856513008350768379327522337293406991874190438022488122491423803255911679568431650118691563299897499744000766629802092412061775590767952749462193621) (1584178244607342185135812364950068400674196743940409713276062674420414710882855949528301209541088435752353529650809147261914547473258730592244329216346046731386880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G003082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1584178244607342185135812364950068400674196743940409713276062674420414710882855949528301209541088435752353529650809147261914547473258730592244329216346046731386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (151079010449156015885907398695952262942714380640068980529409663621942015732083888008909340814694255423770287480431475378219084498716233309959824487337689088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-312473551451897856513008350768379327522337293406991874190438022488122491423803255911679568431650118691563299897499744000766629802092412061775590767952749462193621 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1584178244607342185135812364950068400674196743940409713276062674420414710882855949528301209541088435752353529650809147261914547473258730592244329216346046731386880) * (151079010449156015885907398695952262942714380640068980529409663621942015732083888008909340814694255423770287480431475378219084498716233309959824487337689088000000000000000000000 : Int) = (74920190077026821494794467786003186995669637183314574604522706842399908716486673572239314751778448167386230876476013516266686640544859131178444989597322208149520171370465088571 : Int) * 1584178244607342185135812364950068400674196743940409713276062674420414710882855949528301209541088435752353529650809147261914547473258730592244329216346046731386880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P07LogY) * q11EdgeS000G003082P07LogP6) / ((1 : Rat) - (q11EdgeS000G003082P07LogY ^ 2))))) + ((q11EdgeS000G003082P07LogK : Rat) * L2.lo)) = N3.frac (74920190077026821494794467786003186995669637183314574604522706842399908716486673572239314751778448167386230876476013516266686640544859131178444989597322208149520171370465088571) (151079010449156015885907398695952262942714380640068980529409663621942015732083888008909340814694255423770287480431475378219084498716233309959824487337689088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (266021164784688825542749386829345328212470282167372032573332558356169343574749351818044830213455992629984533578011219600222846597091423265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4114748687291797883469642506363814027725186347897168086431331621871207041254171297476107037769060872084035141950153629251726097333139559979855400561937783717888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1584178244607342185135812364950068400674196743940409713276062674420414710882855949528301209541088435752353529650809147261914547473258730592244329216346046731386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-52471733155366966274933599610327183532965908238530186403841833193622497192468334053159549197910663368973174406512574723399195648467099368 : Int) * 4114748687291797883469642506363814027725186347897168086431331621871207041254171297476107037769060872084035141950153629251726097333139559979855400561937783717888 + (665360780469743090595750142674090545832380257334133046856063630361686820916386458350768301317980998320234527987940250469387070121240390604176295509 : Int) * 266021164784688825542749386829345328212470282167372032573332558356169343574749351818044830213455992629984533578011219600222846597091423265) * (1584178244607342185135812364950068400674196743940409713276062674420414710882855949528301209541088435752353529650809147261914547473258730592244329216346046731386880 : Int) = (-312473551451385528712046648588620599912478243686700941392290740042043322428424757059573950858720027099548454528793163414215915809230984017782235667187533714651691 : Int) * 266021164784688825542749386829345328212470282167372032573332558356169343574749351818044830213455992629984533578011219600222846597091423265 * 4114748687291797883469642506363814027725186347897168086431331621871207041254171297476107037769060872084035141950153629251726097333139559979855400561937783717888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P07LogY) * q11EdgeS000G003082P07LogP6) / ((1 : Rat) - (q11EdgeS000G003082P07LogY ^ 2))))) = N3.frac (-312473551451385528712046648588620599912478243686700941392290740042043322428424757059573950858720027099548454528793163414215915809230984017782235667187533714651691) (1584178244607342185135812364950068400674196743940409713276062674420414710882855949528301209541088435752353529650809147261914547473258730592244329216346046731386880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1584178244607342185135812364950068400674196743940409713276062674420414710882855949528301209541088435752353529650809147261914547473258730592244329216346046731386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902686146107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1584178244607342185135812364950068400674196743940409713276062674420414710882855949528301209541088435752353529650809147261914547473258730592244329216346046731386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-312473551451385528712046648588620599912478243686700941392290740042043322428424757059573950858720027099548454528793163414215915809230984017782235667187533714651691 : Int) * 902686146107 + (1 : Int) * 1584178244607342185135812364950068400674196743940409713276062674420414710882855949528301209541088435752353529650809147261914547473258730592244329216346046731386880) * (1584178244607342185135812364950068400674196743940409713276062674420414710882855949528301209541088435752353529650809147261914547473258730592244329216346046731386880 : Int) = (-312473551449630568528554964153815723522555287422617056334323500549178026976461735465219258459428070842122023264822346491535536335970391909576361667860401234999851 : Int) * 1584178244607342185135812364950068400674196743940409713276062674420414710882855949528301209541088435752353529650809147261914547473258730592244329216346046731386880 * 902686146107 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P07LogY) * q11EdgeS000G003082P07LogP6) / ((1 : Rat) - (q11EdgeS000G003082P07LogY ^ 2))))) + ((q11EdgeS000G003082P07LogUp - q11EdgeS000G003082P07LogDown) / q11EdgeS000G003082P07LogDown)) = N3.frac (-312473551449630568528554964153815723522555287422617056334323500549178026976461735465219258459428070842122023264822346491535536335970391909576361667860401234999851) (1584178244607342185135812364950068400674196743940409713276062674420414710882855949528301209541088435752353529650809147261914547473258730592244329216346046731386880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G003082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1584178244607342185135812364950068400674196743940409713276062674420414710882855949528301209541088435752353529650809147261914547473258730592244329216346046731386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (151079010449156015885907398695952262942714380640068980529409663621942015732083888008909340814694255423770287480431475378219084498716233309959824487337689088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-312473551449630568528554964153815723522555287422617056334323500549178026976461735465219258459428070842122023264822346491535536335970391909576361667860401234999851 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1584178244607342185135812364950068400674196743940409713276062674420414710882855949528301209541088435752353529650809147261914547473258730592244329216346046731386880) * (151079010449156015885907398695952262942714380640068980529409663621942015732083888008909340814694255423770287480431475378219084498716233309959824487337689088000000000000000000000 : Int) = (74920190077243046926812515582173511911070887865127326971236108511223615740166176357052311109038666196310178958657799666720582876561402452736552713554918696891014763008681683909 : Int) * 1584178244607342185135812364950068400674196743940409713276062674420414710882855949528301209541088435752353529650809147261914547473258730592244329216346046731386880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P07LogY) * q11EdgeS000G003082P07LogP6) / ((1 : Rat) - (q11EdgeS000G003082P07LogY ^ 2))))) + ((q11EdgeS000G003082P07LogUp - q11EdgeS000G003082P07LogDown) / q11EdgeS000G003082P07LogDown)) + ((q11EdgeS000G003082P07LogK : Rat) * L2.hi)) = N3.frac (74920190077243046926812515582173511911070887865127326971236108511223615740166176357052311109038666196310178958657799666720582876561402452736552713554918696891014763008681683909) (151079010449156015885907398695952262942714380640068980529409663621942015732083888008909340814694255423770287480431475378219084498716233309959824487337689088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (151079010449156015885907398695952262942714380640068980529409663621942015732083888008909340814694255423770287480431475378219084498716233309959824487337689088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545248607996 : Int) * 151079010449156015885907398695952262942714380640068980529409663621942015732083888008909340814694255423770287480431475378219084498716233309959824487337689088000000000000000000000 ≤ (74920190077026821494794467786003186995669637183314574604522706842399908716486673572239314751778448167386230876476013516266686640544859131178444989597322208149520171370465088571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63626929332578893622601953551247108756640495404306622346293047073000534067035562776739583289656487513484768451258642221063401606667259231273824633794868768886542264880223748096 rfl
  have hInt115 : (74920190077026821494794467786003186995669637183314574604522706842399908716486673572239314751778448167386230876476013516266686640544859131178444989597322208149520171370465088571 : Int) * 1099511627776 < ((545248607996 : Int)+1) * 151079010449156015885907398695952262942714380640068980529409663621942015732083888008909340814694255423770287480431475378219084498716233309959824487337689088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87452081116577122263305445144705154186073885235762358183116616548941481665048325232169757525037767910285519029172833157155682892048974078685999853542820319113457735119776251903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P07LogY) * q11EdgeS000G003082P07LogP6) / ((1 : Rat) - (q11EdgeS000G003082P07LogY ^ 2))))) + ((q11EdgeS000G003082P07LogK : Rat) * L2.lo))) = N3.frac (545248607996) 1099511627776 := root129_rdn_cert (545248607996 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (151079010449156015885907398695952262942714380640068980529409663621942015732083888008909340814694255423770287480431475378219084498716233309959824487337689088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545248607998 : Int)-1) * 151079010449156015885907398695952262942714380640068980529409663621942015732083888008909340814694255423770287480431475378219084498716233309959824487337689088000000000000000000000 < (74920190077243046926812515582173511911070887865127326971236108511223615740166176357052311109038666196310178958657799666720582876561402452736552713554918696891014763008681683909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150290295608155438713697961534933475160095307924086389979352364235432802191014351298971003065794637637923592795523458546793342659127842060289388283199955808122469494621296656383 rfl
  have hInt119 : (74920190077243046926812515582173511911070887865127326971236108511223615740166176357052311109038666196310178958657799666720582876561402452736552713554918696891014763008681683909 : Int) * 1099511627776 ≤ (545248607998 : Int) * 151079010449156015885907398695952262942714380640068980529409663621942015732083888008909340814694255423770287480431475378219084498716233309959824487337689088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 788714841000577172209437161018787782619072715982590550057299386509213541069536709938337748899617785846694684908016831425741839588391249670436204137733279877530505378703343616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P07LogY) * q11EdgeS000G003082P07LogP6) / ((1 : Rat) - (q11EdgeS000G003082P07LogY ^ 2))))) + ((q11EdgeS000G003082P07LogUp - q11EdgeS000G003082P07LogDown) / q11EdgeS000G003082P07LogDown)) + ((q11EdgeS000G003082P07LogK : Rat) * L2.hi))) = N3.frac (545248607998) 1099511627776 := root129_rup_cert (545248607998 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G003082P07LogPositive.lo = N3.frac (136312151999) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G003082P07LogPositive.hi = N3.frac (272624303999) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545248607996 : Int) * 274877906944 = (136312151999 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P07LogY) * q11EdgeS000G003082P07LogP6) / ((1 : Rat) - (q11EdgeS000G003082P07LogY ^ 2))))) + ((q11EdgeS000G003082P07LogK : Rat) * L2.lo))) = q11EdgeS000G003082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545248607998 : Int) * 549755813888 = (272624303999 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G003082P07LogY * q11EdgeS000G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P07LogY) * q11EdgeS000G003082P07LogP6) / ((1 : Rat) - (q11EdgeS000G003082P07LogY ^ 2))))) + ((q11EdgeS000G003082P07LogUp - q11EdgeS000G003082P07LogDown) / q11EdgeS000G003082P07LogDown)) + ((q11EdgeS000G003082P07LogK : Rat) * L2.hi))) = q11EdgeS000G003082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G003082P07LogValue : QI := ⟨((136312151999 : Rat) / 274877906944), ((272624303999 : Rat) / 549755813888)⟩
theorem q11EdgeS000G003082P07LogValue_exact : logI q11EdgeS000G003082P07LogArgument = q11EdgeS000G003082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G003082P07LogArgument q11EdgeS000G003082P07LogK q11EdgeS000G003082P07LogPositive q11EdgeS000G003082P07LogValue q11EdgeS000G003082P07LogK_exact q11EdgeS000G003082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P07LogArgument = N3.frac (641406328143444042017641537875185552320169) (390630630016604527751172944022647437890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390630630016604527751172944022647437890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390630630016604527751172944022647437890624 rfl
  have hInt7 : (0 : Int) * 390630630016604527751172944022647437890625 < (641406328143444042017641537875185552320169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641406328143444042017641537875185552320168 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G003082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082P07LogPositive.lo = N3.frac (136312151999) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G003082P07LogPositive.hi = N3.frac (272624303999) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G003082P07LogValue.lo = N3.frac (136312151999) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G003082P07LogValue.hi = N3.frac (272624303999) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (136312151999 : Int) * 274877906944 = (136312151999 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G003082P07LogPositive.lo = q11EdgeS000G003082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (272624303999 : Int) * 549755813888 = (272624303999 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G003082P07LogPositive.hi = q11EdgeS000G003082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G003082P07AtanMagnitude : Rat := ((800869256502955679987 : Rat) / 3842151981250000000)
def q11EdgeS000G003082P07AtanReduced : Rat := ((3842151981250000000 : Rat) / 800869256502955679987)
def q11EdgeS000G003082P07AtanRatio : Rat := ((3842151981250000000 : Rat) / 800869256502955679987)
def q11EdgeS000G003082P07AtanDown : Rat := ((2637440971 : Rat) / 549755813888)
def q11EdgeS000G003082P07AtanUp : Rat := ((5274881943 : Rat) / 1099511627776)
def q11EdgeS000G003082P07AtanIndex : Nat := 0
theorem q11EdgeS000G003082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G003082P07AtanArgument = q11EdgeS000G003082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G003082P07AtanArgument = N3.frac (800869256502955679987) (3842151981250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3842151981250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3842151981249999999 rfl
  have hInt5 : (0 : Int) * 3842151981250000000 ≤ (800869256502955679987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800869256502955679987 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G003082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G003082P07AtanMagnitude = N3.frac (800869256502955679987) (3842151981250000000) := rfl
  have hInt8 : (3842151981250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3842151981250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800869256502955679987 : Int) * 3842151981250000000 = (800869256502955679987 : Int) * 3842151981250000000 := rfl
  have hBridge11 : q11EdgeS000G003082P07AtanArgument = q11EdgeS000G003082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G003082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G003082P07AtanMagnitude = q11EdgeS000G003082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G003082P07AtanMagnitude = N3.frac (800869256502955679987) (3842151981250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3842151981250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3842151981249999999 rfl
  have hInt5 : (1 : Int) * 3842151981250000000 < (800869256502955679987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 797027104521705679986 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G003082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3842151981250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (800869256502955679987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800869256502955679987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3842151981250000000 * (800869256502955679987 : Int) = (3842151981250000000 : Int) * 1 * (800869256502955679987 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G003082P07AtanMagnitude) = N3.frac (3842151981250000000) (800869256502955679987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G003082P07AtanReduced = N3.frac (3842151981250000000) (800869256502955679987) := rfl
  have hInt14 : (800869256502955679987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (800869256502955679987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3842151981250000000 : Int) * 800869256502955679987 = (3842151981250000000 : Int) * 800869256502955679987 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G003082P07AtanMagnitude) = q11EdgeS000G003082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G003082P07AtanIndex_exact : atIdx q11EdgeS000G003082P07AtanReduced = q11EdgeS000G003082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G003082P07AtanReduced = N3.frac (3842151981250000000) (800869256502955679987) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (800869256502955679987 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800869256502955679986 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3842151981250000000 : Int) * 8 < (1 : Int) * 800869256502955679987 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 770132040652955679986 rfl
  have hBridge13 : q11EdgeS000G003082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G003082P07AtanIndex]
theorem q11EdgeS000G003082P07AtanRatio_exact : (q11EdgeS000G003082P07AtanReduced - (q11EdgeS000G003082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G003082P07AtanReduced * ((q11EdgeS000G003082P07AtanIndex : Rat) / 4)) = q11EdgeS000G003082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G003082P07AtanReduced = N3.frac (3842151981250000000) (800869256502955679987) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G003082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G003082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G003082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G003082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (800869256502955679987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800869256502955679987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3842151981250000000 : Int) * 1 - (0 : Int) * 800869256502955679987) * (800869256502955679987 : Int) = (3842151981250000000 : Int) * 800869256502955679987 * 1 := rfl
  have hBridge16 : (q11EdgeS000G003082P07AtanReduced - ((q11EdgeS000G003082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (3842151981250000000) (800869256502955679987) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (800869256502955679987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3842151981250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 800869256502955679987 * 1 := rfl
  have hBridge22 : (q11EdgeS000G003082P07AtanReduced * ((q11EdgeS000G003082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G003082P07AtanReduced * ((q11EdgeS000G003082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (800869256502955679987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800869256502955679987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3842151981250000000 : Int) * 1 * (800869256502955679987 : Int) = (3842151981250000000 : Int) * 800869256502955679987 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082P07AtanReduced - ((q11EdgeS000G003082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082P07AtanReduced * ((q11EdgeS000G003082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3842151981250000000) (800869256502955679987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G003082P07AtanRatio = N3.frac (3842151981250000000) (800869256502955679987) := rfl
  have hInt35 : (800869256502955679987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (800869256502955679987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3842151981250000000 : Int) * 800869256502955679987 = (3842151981250000000 : Int) * 800869256502955679987 := rfl
  have hBridge38 : ((q11EdgeS000G003082P07AtanReduced - ((q11EdgeS000G003082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082P07AtanReduced * ((q11EdgeS000G003082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G003082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G003082P07AtanDown_exact : rdn q11EdgeS000G003082P07AtanRatio = q11EdgeS000G003082P07AtanDown := by
  have hBridge1 : q11EdgeS000G003082P07AtanRatio = N3.frac (3842151981250000000) (800869256502955679987) := rfl
  have hInt2 : 0 < (800869256502955679987 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5274881942 : Int) * 800869256502955679987 ≤ (3842151981250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36563945210242905246 rfl
  have hInt4 : (3842151981250000000 : Int) * 1099511627776 < ((5274881942 : Int)+1) * 800869256502955679987 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 764305311292712774740 rfl
  have hBridge5 : (rdn q11EdgeS000G003082P07AtanRatio) = N3.frac (5274881942) 1099511627776 := root129_rdn_cert (5274881942 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082P07AtanDown = N3.frac (2637440971) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5274881942 : Int) * 549755813888 = (2637440971 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G003082P07AtanRatio) = q11EdgeS000G003082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G003082P07AtanUp_exact : rup q11EdgeS000G003082P07AtanRatio = q11EdgeS000G003082P07AtanUp := by
  have hBridge1 : q11EdgeS000G003082P07AtanRatio = N3.frac (3842151981250000000) (800869256502955679987) := rfl
  have hInt2 : 0 < (800869256502955679987 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5274881943 : Int)-1) * 800869256502955679987 < (3842151981250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36563945210242905245 rfl
  have hInt4 : (3842151981250000000 : Int) * 1099511627776 ≤ (5274881943 : Int) * 800869256502955679987 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764305311292712774741 rfl
  have hBridge5 : (rup q11EdgeS000G003082P07AtanRatio) = N3.frac (5274881943) 1099511627776 := root129_rup_cert (5274881943 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082P07AtanUp = N3.frac (5274881943) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5274881943 : Int) * 1099511627776 = (5274881943 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G003082P07AtanRatio) = q11EdgeS000G003082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G003082P07AtanH0 : Rat := ((794338350849211161220565580051745805813075493128207431010125533079790396282819107053904462417963352894891044301902548887 : Rat) / (315 * 2 ^ 390))
def q11EdgeS000G003082P07AtanH1 : Rat := ((876076334581823207891888942058812509559177011407257452233783010905134474185279800660966994087153 : Rat) / (315 * 2 ^ 312))
def q11EdgeS000G003082P07AtanH2 : Rat := ((1739211487060417126260294122533136252130101690456059385403728387194853447 : Rat) / (315 * 2 ^ 234))
def q11EdgeS000G003082P07AtanH3 : Rat := ((822079954821037191036999437476425956021691465869 : Rat) / (63 * 2 ^ 156))
def q11EdgeS000G003082P07AtanH4 : Rat := ((302225763553304604148765 : Rat) / (9 * 2 ^ 78))
def q11EdgeS000G003082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082P07AtanP1 : Rat := ((6956094875509422841 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G003082P07AtanP2 : Rat := ((48387255917088452852235591380932511281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G003082P07AtanP3 : Rat := ((336586342924821985184592389597779222605233538001031569321 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G003082P07AtanP4 : Rat := ((2341326535185811492484432115357110326281628700737422934463982292849192260961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G003082P07AtanP5 : Rat := ((16286489513300255710850101808312873491934074083817320653969164885672214106157404181008966010201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G003082P07AtanP6 : Rat := ((113290366243505862844215998632281145082095948003446631241789247881807399376200804671539021223683239531264028401041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G003082P07AtanH6_exact : hsum (-q11EdgeS000G003082P07AtanDown ^ 2) 6 0 = q11EdgeS000G003082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G003082P07AtanDown = N3.frac (2637440971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2637440971 : Int) * (2637440971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6956094875509422841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P07AtanDown ^ 2) = (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) := pow_two q11EdgeS000G003082P07AtanDown
  have hBridge8 : (q11EdgeS000G003082P07AtanDown ^ 2) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P07AtanDown ^ 2)) = N3.frac (-6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G003082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G003082P07AtanH5_exact : hsum (-q11EdgeS000G003082P07AtanDown ^ 2) 5 1 = q11EdgeS000G003082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G003082P07AtanDown = N3.frac (2637440971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2637440971 : Int) * (2637440971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6956094875509422841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P07AtanDown ^ 2) = (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) := pow_two q11EdgeS000G003082P07AtanDown
  have hBridge8 : (q11EdgeS000G003082P07AtanDown ^ 2) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P07AtanDown ^ 2)) = N3.frac (-6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6956094875509422841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P07AtanDown ^ 2)) * q11EdgeS000G003082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082P07AtanDown ^ 2)) * q11EdgeS000G003082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082P07AtanDown ^ 2)) * q11EdgeS000G003082P07AtanH6)) = q11EdgeS000G003082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P07AtanDown ^ 2) 5 0 q11EdgeS000G003082P07AtanH6 q11EdgeS000G003082P07AtanH5 q11EdgeS000G003082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b710428bf7fd16e6 : q11EdgeS000G003082P07AtanH4 = N3.frac (302225763553304604148765) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G003082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P07AtanH4_exact : hsum (-q11EdgeS000G003082P07AtanDown ^ 2) 4 2 = q11EdgeS000G003082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G003082P07AtanDown = N3.frac (2637440971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2637440971 : Int) * (2637440971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6956094875509422841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P07AtanDown ^ 2) = (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) := pow_two q11EdgeS000G003082P07AtanDown
  have hBridge8 : (q11EdgeS000G003082P07AtanDown ^ 2) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P07AtanDown ^ 2)) = N3.frac (-6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P07AtanH4 = N3.frac (302225763553304604148765) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b710428bf7fd16e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-6956094875509422841 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-632372261409947531 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P07AtanDown ^ 2)) * q11EdgeS000G003082P07AtanH5) = N3.frac (-632372261409947531) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-632372261409947531 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302225763553304604148765 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082P07AtanDown ^ 2)) * q11EdgeS000G003082P07AtanH5)) = N3.frac (302225763553304604148765) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302225763553304604148765 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302225763553304604148765 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082P07AtanDown ^ 2)) * q11EdgeS000G003082P07AtanH5)) = q11EdgeS000G003082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P07AtanDown ^ 2) 4 1 q11EdgeS000G003082P07AtanH5 q11EdgeS000G003082P07AtanH4 q11EdgeS000G003082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_197d0e4744a4b141 : q11EdgeS000G003082P07AtanH3 = N3.frac (822079954821037191036999437476425956021691465869) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G003082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P07AtanH3_exact : hsum (-q11EdgeS000G003082P07AtanDown ^ 2) 3 3 = q11EdgeS000G003082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G003082P07AtanDown = N3.frac (2637440971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2637440971 : Int) * (2637440971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6956094875509422841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P07AtanDown ^ 2) = (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) := pow_two q11EdgeS000G003082P07AtanDown
  have hBridge8 : (q11EdgeS000G003082P07AtanDown ^ 2) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P07AtanDown ^ 2)) = N3.frac (-6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P07AtanH3 = N3.frac (822079954821037191036999437476425956021691465869) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_197d0e4744a4b141
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P07AtanH4 = N3.frac (302225763553304604148765) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b710428bf7fd16e6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-6956094875509422841 : Int) * (302225763553304604148765 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-2102311085100064653325846640463219252941365 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P07AtanDown ^ 2)) * q11EdgeS000G003082P07AtanH4) = N3.frac (-2102311085100064653325846640463219252941365) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-2102311085100064653325846640463219252941365 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (822079954821037191036999437476425956021691465869 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082P07AtanDown ^ 2)) * q11EdgeS000G003082P07AtanH4)) = N3.frac (822079954821037191036999437476425956021691465869) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (822079954821037191036999437476425956021691465869 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (822079954821037191036999437476425956021691465869 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082P07AtanDown ^ 2)) * q11EdgeS000G003082P07AtanH4)) = q11EdgeS000G003082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P07AtanDown ^ 2) 3 2 q11EdgeS000G003082P07AtanH4 q11EdgeS000G003082P07AtanH3 q11EdgeS000G003082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bdb10e09e1302c6b : q11EdgeS000G003082P07AtanH2 = N3.frac (1739211487060417126260294122533136252130101690456059385403728387194853447) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G003082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P07AtanH2_exact : hsum (-q11EdgeS000G003082P07AtanDown ^ 2) 2 4 = q11EdgeS000G003082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G003082P07AtanDown = N3.frac (2637440971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2637440971 : Int) * (2637440971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6956094875509422841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P07AtanDown ^ 2) = (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) := pow_two q11EdgeS000G003082P07AtanDown
  have hBridge8 : (q11EdgeS000G003082P07AtanDown ^ 2) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P07AtanDown ^ 2)) = N3.frac (-6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P07AtanH2 = N3.frac (1739211487060417126260294122533136252130101690456059385403728387194853447) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bdb10e09e1302c6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P07AtanH3 = N3.frac (822079954821037191036999437476425956021691465869) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_197d0e4744a4b141
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-6956094875509422841 : Int) * (822079954821037191036999437476425956021691465869 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-5718466160989634652870952134832377515554106175605299445543440513829 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P07AtanDown ^ 2)) * q11EdgeS000G003082P07AtanH3) = N3.frac (-5718466160989634652870952134832377515554106175605299445543440513829) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-5718466160989634652870952134832377515554106175605299445543440513829 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1739211487060417126260294122533136252130101690456059385403728387194853447 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082P07AtanDown ^ 2)) * q11EdgeS000G003082P07AtanH3)) = N3.frac (1739211487060417126260294122533136252130101690456059385403728387194853447) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1739211487060417126260294122533136252130101690456059385403728387194853447 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1739211487060417126260294122533136252130101690456059385403728387194853447 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082P07AtanDown ^ 2)) * q11EdgeS000G003082P07AtanH3)) = q11EdgeS000G003082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P07AtanDown ^ 2) 2 3 q11EdgeS000G003082P07AtanH3 q11EdgeS000G003082P07AtanH2 q11EdgeS000G003082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7838d2999a9764a5 : q11EdgeS000G003082P07AtanH1 = N3.frac (876076334581823207891888942058812509559177011407257452233783010905134474185279800660966994087153) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G003082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P07AtanH1_exact : hsum (-q11EdgeS000G003082P07AtanDown ^ 2) 1 5 = q11EdgeS000G003082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G003082P07AtanDown = N3.frac (2637440971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2637440971 : Int) * (2637440971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6956094875509422841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P07AtanDown ^ 2) = (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) := pow_two q11EdgeS000G003082P07AtanDown
  have hBridge8 : (q11EdgeS000G003082P07AtanDown ^ 2) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P07AtanDown ^ 2)) = N3.frac (-6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P07AtanH1 = N3.frac (876076334581823207891888942058812509559177011407257452233783010905134474185279800660966994087153) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7838d2999a9764a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P07AtanH2 = N3.frac (1739211487060417126260294122533136252130101690456059385403728387194853447) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bdb10e09e1302c6b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-6956094875509422841 : Int) * (1739211487060417126260294122533136252130101690456059385403728387194853447 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-12098120112568090444179612292849945838515340588410439808273553197835216936049934388549382927 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P07AtanDown ^ 2)) * q11EdgeS000G003082P07AtanH2) = N3.frac (-12098120112568090444179612292849945838515340588410439808273553197835216936049934388549382927) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-12098120112568090444179612292849945838515340588410439808273553197835216936049934388549382927 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (876076334581823207891888942058812509559177011407257452233783010905134474185279800660966994087153 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082P07AtanDown ^ 2)) * q11EdgeS000G003082P07AtanH2)) = N3.frac (876076334581823207891888942058812509559177011407257452233783010905134474185279800660966994087153) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (876076334581823207891888942058812509559177011407257452233783010905134474185279800660966994087153 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (876076334581823207891888942058812509559177011407257452233783010905134474185279800660966994087153 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082P07AtanDown ^ 2)) * q11EdgeS000G003082P07AtanH2)) = q11EdgeS000G003082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P07AtanDown ^ 2) 1 4 q11EdgeS000G003082P07AtanH2 q11EdgeS000G003082P07AtanH1 q11EdgeS000G003082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_989439417ed9e587 : q11EdgeS000G003082P07AtanH0 = N3.frac (794338350849211161220565580051745805813075493128207431010125533079790396282819107053904462417963352894891044301902548887) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G003082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P07AtanH0_exact : hsum (-q11EdgeS000G003082P07AtanDown ^ 2) 0 6 = q11EdgeS000G003082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G003082P07AtanDown = N3.frac (2637440971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2637440971 : Int) * (2637440971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6956094875509422841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P07AtanDown ^ 2) = (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) := pow_two q11EdgeS000G003082P07AtanDown
  have hBridge8 : (q11EdgeS000G003082P07AtanDown ^ 2) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P07AtanDown ^ 2)) = N3.frac (-6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P07AtanH0 = N3.frac (794338350849211161220565580051745805813075493128207431010125533079790396282819107053904462417963352894891044301902548887) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_989439417ed9e587
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P07AtanH1 = N3.frac (876076334581823207891888942058812509559177011407257452233783010905134474185279800660966994087153) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7838d2999a9764a5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-6956094875509422841 : Int) * (876076334581823207891888942058812509559177011407257452233783010905134474185279800660966994087153 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-6094070101539698979868367149448497332050564375973815712061949803354630564658872207145280516546423770575982682861673 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P07AtanDown ^ 2)) * q11EdgeS000G003082P07AtanH1) = N3.frac (-6094070101539698979868367149448497332050564375973815712061949803354630564658872207145280516546423770575982682861673) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-6094070101539698979868367149448497332050564375973815712061949803354630564658872207145280516546423770575982682861673 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (794338350849211161220565580051745805813075493128207431010125533079790396282819107053904462417963352894891044301902548887 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082P07AtanDown ^ 2)) * q11EdgeS000G003082P07AtanH1)) = N3.frac (794338350849211161220565580051745805813075493128207431010125533079790396282819107053904462417963352894891044301902548887) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (794338350849211161220565580051745805813075493128207431010125533079790396282819107053904462417963352894891044301902548887 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (794338350849211161220565580051745805813075493128207431010125533079790396282819107053904462417963352894891044301902548887 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082P07AtanDown ^ 2)) * q11EdgeS000G003082P07AtanH1)) = q11EdgeS000G003082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P07AtanDown ^ 2) 0 5 q11EdgeS000G003082P07AtanH1 q11EdgeS000G003082P07AtanH0 q11EdgeS000G003082P07AtanH1_exact hBridge33
theorem q11EdgeS000G003082P07AtanP0_exact : (q11EdgeS000G003082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G003082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G003082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8e856d6e2211f9fa : q11EdgeS000G003082P07AtanP1 = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G003082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P07AtanP1_exact : (q11EdgeS000G003082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G003082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G003082P07AtanP1 = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8e856d6e2211f9fa
  have hBridge2 : q11EdgeS000G003082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082P07AtanDown = N3.frac (2637440971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2637440971 : Int) * (2637440971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6956094875509422841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P07AtanDown ^ 2) = (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) := pow_two q11EdgeS000G003082P07AtanDown
  have hBridge10 : (q11EdgeS000G003082P07AtanDown ^ 2) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6956094875509422841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6956094875509422841 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P07AtanP0 * (q11EdgeS000G003082P07AtanDown ^ 2)) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6956094875509422841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (6956094875509422841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P07AtanP0 * (q11EdgeS000G003082P07AtanDown ^ 2)) = q11EdgeS000G003082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P07AtanDown ^ 2) 0 q11EdgeS000G003082P07AtanP0 q11EdgeS000G003082P07AtanP1 q11EdgeS000G003082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cd573fda7b027759 : q11EdgeS000G003082P07AtanP2 = N3.frac (48387255917088452852235591380932511281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G003082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P07AtanP2_exact : (q11EdgeS000G003082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G003082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G003082P07AtanP2 = N3.frac (48387255917088452852235591380932511281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cd573fda7b027759
  have hBridge2 : q11EdgeS000G003082P07AtanP1 = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8e856d6e2211f9fa
  have hBridge3 : q11EdgeS000G003082P07AtanDown = N3.frac (2637440971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2637440971 : Int) * (2637440971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6956094875509422841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P07AtanDown ^ 2) = (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) := pow_two q11EdgeS000G003082P07AtanDown
  have hBridge10 : (q11EdgeS000G003082P07AtanDown ^ 2) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6956094875509422841 : Int) * (6956094875509422841 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (48387255917088452852235591380932511281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P07AtanP1 * (q11EdgeS000G003082P07AtanDown ^ 2)) = N3.frac (48387255917088452852235591380932511281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48387255917088452852235591380932511281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (48387255917088452852235591380932511281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P07AtanP1 * (q11EdgeS000G003082P07AtanDown ^ 2)) = q11EdgeS000G003082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P07AtanDown ^ 2) 1 q11EdgeS000G003082P07AtanP1 q11EdgeS000G003082P07AtanP2 q11EdgeS000G003082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_43685420610eb01a : q11EdgeS000G003082P07AtanP3 = N3.frac (336586342924821985184592389597779222605233538001031569321) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G003082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P07AtanP3_exact : (q11EdgeS000G003082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G003082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G003082P07AtanP3 = N3.frac (336586342924821985184592389597779222605233538001031569321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_43685420610eb01a
  have hBridge2 : q11EdgeS000G003082P07AtanP2 = N3.frac (48387255917088452852235591380932511281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cd573fda7b027759
  have hBridge3 : q11EdgeS000G003082P07AtanDown = N3.frac (2637440971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2637440971 : Int) * (2637440971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6956094875509422841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P07AtanDown ^ 2) = (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) := pow_two q11EdgeS000G003082P07AtanDown
  have hBridge10 : (q11EdgeS000G003082P07AtanDown ^ 2) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48387255917088452852235591380932511281 : Int) * (6956094875509422841 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (336586342924821985184592389597779222605233538001031569321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P07AtanP2 * (q11EdgeS000G003082P07AtanDown ^ 2)) = N3.frac (336586342924821985184592389597779222605233538001031569321) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (336586342924821985184592389597779222605233538001031569321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (336586342924821985184592389597779222605233538001031569321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P07AtanP2 * (q11EdgeS000G003082P07AtanDown ^ 2)) = q11EdgeS000G003082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P07AtanDown ^ 2) 2 q11EdgeS000G003082P07AtanP2 q11EdgeS000G003082P07AtanP3 q11EdgeS000G003082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c8db35656162e9db : q11EdgeS000G003082P07AtanP4 = N3.frac (2341326535185811492484432115357110326281628700737422934463982292849192260961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G003082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P07AtanP4_exact : (q11EdgeS000G003082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G003082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G003082P07AtanP4 = N3.frac (2341326535185811492484432115357110326281628700737422934463982292849192260961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c8db35656162e9db
  have hBridge2 : q11EdgeS000G003082P07AtanP3 = N3.frac (336586342924821985184592389597779222605233538001031569321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_43685420610eb01a
  have hBridge3 : q11EdgeS000G003082P07AtanDown = N3.frac (2637440971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2637440971 : Int) * (2637440971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6956094875509422841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P07AtanDown ^ 2) = (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) := pow_two q11EdgeS000G003082P07AtanDown
  have hBridge10 : (q11EdgeS000G003082P07AtanDown ^ 2) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (336586342924821985184592389597779222605233538001031569321 : Int) * (6956094875509422841 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2341326535185811492484432115357110326281628700737422934463982292849192260961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P07AtanP3 * (q11EdgeS000G003082P07AtanDown ^ 2)) = N3.frac (2341326535185811492484432115357110326281628700737422934463982292849192260961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2341326535185811492484432115357110326281628700737422934463982292849192260961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2341326535185811492484432115357110326281628700737422934463982292849192260961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P07AtanP3 * (q11EdgeS000G003082P07AtanDown ^ 2)) = q11EdgeS000G003082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P07AtanDown ^ 2) 3 q11EdgeS000G003082P07AtanP3 q11EdgeS000G003082P07AtanP4 q11EdgeS000G003082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fa9f685dfc60e402 : q11EdgeS000G003082P07AtanP5 = N3.frac (16286489513300255710850101808312873491934074083817320653969164885672214106157404181008966010201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G003082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P07AtanP5_exact : (q11EdgeS000G003082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G003082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G003082P07AtanP5 = N3.frac (16286489513300255710850101808312873491934074083817320653969164885672214106157404181008966010201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fa9f685dfc60e402
  have hBridge2 : q11EdgeS000G003082P07AtanP4 = N3.frac (2341326535185811492484432115357110326281628700737422934463982292849192260961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c8db35656162e9db
  have hBridge3 : q11EdgeS000G003082P07AtanDown = N3.frac (2637440971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2637440971 : Int) * (2637440971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6956094875509422841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P07AtanDown ^ 2) = (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) := pow_two q11EdgeS000G003082P07AtanDown
  have hBridge10 : (q11EdgeS000G003082P07AtanDown ^ 2) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2341326535185811492484432115357110326281628700737422934463982292849192260961 : Int) * (6956094875509422841 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (16286489513300255710850101808312873491934074083817320653969164885672214106157404181008966010201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P07AtanP4 * (q11EdgeS000G003082P07AtanDown ^ 2)) = N3.frac (16286489513300255710850101808312873491934074083817320653969164885672214106157404181008966010201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16286489513300255710850101808312873491934074083817320653969164885672214106157404181008966010201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (16286489513300255710850101808312873491934074083817320653969164885672214106157404181008966010201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P07AtanP4 * (q11EdgeS000G003082P07AtanDown ^ 2)) = q11EdgeS000G003082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P07AtanDown ^ 2) 4 q11EdgeS000G003082P07AtanP4 q11EdgeS000G003082P07AtanP5 q11EdgeS000G003082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9e7795ae25a3b9b5 : q11EdgeS000G003082P07AtanP6 = N3.frac (113290366243505862844215998632281145082095948003446631241789247881807399376200804671539021223683239531264028401041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G003082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P07AtanP6_exact : (q11EdgeS000G003082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G003082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G003082P07AtanP6 = N3.frac (113290366243505862844215998632281145082095948003446631241789247881807399376200804671539021223683239531264028401041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9e7795ae25a3b9b5
  have hBridge2 : q11EdgeS000G003082P07AtanP5 = N3.frac (16286489513300255710850101808312873491934074083817320653969164885672214106157404181008966010201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fa9f685dfc60e402
  have hBridge3 : q11EdgeS000G003082P07AtanDown = N3.frac (2637440971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2637440971 : Int) * (2637440971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6956094875509422841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P07AtanDown ^ 2) = (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanDown) := pow_two q11EdgeS000G003082P07AtanDown
  have hBridge10 : (q11EdgeS000G003082P07AtanDown ^ 2) = N3.frac (6956094875509422841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16286489513300255710850101808312873491934074083817320653969164885672214106157404181008966010201 : Int) * (6956094875509422841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (113290366243505862844215998632281145082095948003446631241789247881807399376200804671539021223683239531264028401041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P07AtanP5 * (q11EdgeS000G003082P07AtanDown ^ 2)) = N3.frac (113290366243505862844215998632281145082095948003446631241789247881807399376200804671539021223683239531264028401041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113290366243505862844215998632281145082095948003446631241789247881807399376200804671539021223683239531264028401041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (113290366243505862844215998632281145082095948003446631241789247881807399376200804671539021223683239531264028401041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P07AtanP5 * (q11EdgeS000G003082P07AtanDown ^ 2)) = q11EdgeS000G003082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P07AtanDown ^ 2) 5 q11EdgeS000G003082P07AtanP5 q11EdgeS000G003082P07AtanP6 q11EdgeS000G003082P07AtanP5_exact hBridge19
def q11EdgeS000G003082P07AtanSeries : QI := ⟨((8231354263642062139319572865694431717193117691985047460309094728834890896226457542401805926619131946716431024301837591072116316964484817604175323568157479 : Rat) / (4095 * 2 ^ 507)), ((8231354265202555341656485486428039899945748025704785704774736972448378971550542143303487188426635050601404054284738019258257583153742816326351089144548569 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS000G003082P07AtanShifted : QI := ⟨((8231354263642062139319572865694431717193117691985047460309094728834890896226457542401805926619131946716431024301837591072116316964484817604175323568157479 : Rat) / (4095 * 2 ^ 507)), ((8231354265202555341656485486428039899945748025704785704774736972448378971550542143303487188426635050601404054284738019258257583153742816326351089144548569 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS000G003082P07AtanPositive : QI := ⟨((51248745511683044367022390371352111792079354673819304988763703903621357638045852230700886906681343120828682106503781132495624476994195263847876403378637650653944357537611 : Rat) / (78105926513671875 * 2 ^ 507)), ((51248745511712808412945925045537060079960885395315229177427091540147144081290822449710439456337731864750401605861970334675479539249115602150929922656817725881951929809077 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS000G003082P07AtanValue : QI := ⟨((1721833984703 : Rat) / 1099511627776), ((1721833984705 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d9aedd130e72ea83 : q11EdgeS000G003082P07AtanSeries.lo = N3.frac (8231354263642062139319572865694431717193117691985047460309094728834890896226457542401805926619131946716431024301837591072116316964484817604175323568157479) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G003082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_faf0ae52ea92db99 : q11EdgeS000G003082P07AtanSeries.hi = N3.frac (8231354265202555341656485486428039899945748025704785704774736972448378971550542143303487188426635050601404054284738019258257583153742816326351089144548569) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G003082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P07AtanSeries_exact : atser q11EdgeS000G003082P07AtanRatio = q11EdgeS000G003082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G003082P07AtanRatio q11EdgeS000G003082P07AtanDown q11EdgeS000G003082P07AtanUp q11EdgeS000G003082P07AtanH0 q11EdgeS000G003082P07AtanP6 q11EdgeS000G003082P07AtanSeries
    q11EdgeS000G003082P07AtanDown_exact q11EdgeS000G003082P07AtanUp_exact q11EdgeS000G003082P07AtanH0_exact q11EdgeS000G003082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P07AtanDown = N3.frac (2637440971) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G003082P07AtanUp = N3.frac (5274881943) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G003082P07AtanH0 = N3.frac (794338350849211161220565580051745805813075493128207431010125533079790396282819107053904462417963352894891044301902548887) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_989439417ed9e587
  have hBridge7 : q11EdgeS000G003082P07AtanP6 = N3.frac (113290366243505862844215998632281145082095948003446631241789247881807399376200804671539021223683239531264028401041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9e7795ae25a3b9b5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (2637440971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2637440971 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G003082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (2637440971 : Int) * (794338350849211161220565580051745805813075493128207431010125533079790396282819107053904462417963352894891044301902548887 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (2095020511366282159633606028620854688328815273092363234332760996797855003248633216325602734700866273301517096822813875683904249277 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanH0) = N3.frac (2095020511366282159633606028620854688328815273092363234332760996797855003248633216325602734700866273301517096822813875683904249277) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2637440971 : Int) * (113290366243505862844215998632281145082095948003446631241789247881807399376200804671539021223683239531264028401041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (298796653550217725344041865166458255230315011817375794449023569710753800645751844563885212200580731465762583923413152450811 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanP6) = N3.frac (298796653550217725344041865166458255230315011817375794449023569710753800645751844563885212200580731465762583923413152450811) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (298796653550217725344041865166458255230315011817375794449023569710753800645751844563885212200580731465762583923413152450811 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (298796653550217725344041865166458255230315011817375794449023569710753800645751844563885212200580731465762583923413152450811 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanP6) / (13 : Rat)) = N3.frac (298796653550217725344041865166458255230315011817375794449023569710753800645751844563885212200580731465762583923413152450811) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((2095020511366282159633606028620854688328815273092363234332760996797855003248633216325602734700866273301517096822813875683904249277 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (298796653550217725344041865166458255230315011817375794449023569710753800645751844563885212200580731465762583923413152450811 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (8231354263642062139319572865694431717193117691985047460309094728834890896226457542401805926619131946716431024301837591072116316964484817604175323568157479 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanH0) - ((q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanP6) / (13 : Rat))) = N3.frac (8231354263642062139319572865694431717193117691985047460309094728834890896226457542401805926619131946716431024301837591072116316964484817604175323568157479) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((2095020511366282159633606028620854688328815273092363234332760996797855003248633216325602734700866273301517096822813875683904249277 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (298796653550217725344041865166458255230315011817375794449023569710753800645751844563885212200580731465762583923413152450811 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (8231354263642062139319572865882673608929754858951793835363963429629989353671404292904690775536906841123254686377085274758482177787915245475925609612168409 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanH0) + ((q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanP6) / (13 : Rat))) = N3.frac (8231354263642062139319572865882673608929754858951793835363963429629989353671404292904690775536906841123254686377085274758482177787915245475925609612168409) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5274881943 : Int) * 549755813888 - (2637440971 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G003082P07AtanUp - q11EdgeS000G003082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((8231354263642062139319572865882673608929754858951793835363963429629989353671404292904690775536906841123254686377085274758482177787915245475925609612168409 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (8231354265202555341656485486428039899945748025704785704774736972448378971550542143303487188426635050601404054284738019258257583153742816326351089144548569 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanH0) + ((q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G003082P07AtanUp - q11EdgeS000G003082P07AtanDown)) = N3.frac (8231354265202555341656485486428039899945748025704785704774736972448378971550542143303487188426635050601404054284738019258257583153742816326351089144548569) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G003082P07AtanSeries.lo = N3.frac (8231354263642062139319572865694431717193117691985047460309094728834890896226457542401805926619131946716431024301837591072116316964484817604175323568157479) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d9aedd130e72ea83
  have hBridge52 : q11EdgeS000G003082P07AtanSeries.hi = N3.frac (8231354265202555341656485486428039899945748025704785704774736972448378971550542143303487188426635050601404054284738019258257583153742816326351089144548569) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_faf0ae52ea92db99
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (8231354263642062139319572865694431717193117691985047460309094728834890896226457542401805926619131946716431024301837591072116316964484817604175323568157479 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (8231354263642062139319572865694431717193117691985047460309094728834890896226457542401805926619131946716431024301837591072116316964484817604175323568157479 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanH0) - ((q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanP6) / (13 : Rat))) = q11EdgeS000G003082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (8231354265202555341656485486428039899945748025704785704774736972448378971550542143303487188426635050601404054284738019258257583153742816326351089144548569 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (8231354265202555341656485486428039899945748025704785704774736972448378971550542143303487188426635050601404054284738019258257583153742816326351089144548569 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanH0) + ((q11EdgeS000G003082P07AtanDown * q11EdgeS000G003082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G003082P07AtanUp - q11EdgeS000G003082P07AtanDown)) = q11EdgeS000G003082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ee41de0c3c28f6bd : q11EdgeS000G003082P07AtanShifted.lo = N3.frac (8231354263642062139319572865694431717193117691985047460309094728834890896226457542401805926619131946716431024301837591072116316964484817604175323568157479) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G003082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea83138e2702af55 : q11EdgeS000G003082P07AtanShifted.hi = N3.frac (8231354265202555341656485486428039899945748025704785704774736972448378971550542143303487188426635050601404054284738019258257583153742816326351089144548569) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G003082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P07AtanShifted_exact : atanS q11EdgeS000G003082P07AtanReduced = q11EdgeS000G003082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G003082P07AtanReduced q11EdgeS000G003082P07AtanRatio q11EdgeS000G003082P07AtanIndex q11EdgeS000G003082P07AtanSeries q11EdgeS000G003082P07AtanShifted
    q11EdgeS000G003082P07AtanIndex_exact q11EdgeS000G003082P07AtanRatio_exact q11EdgeS000G003082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P07AtanSeries.lo = N3.frac (8231354263642062139319572865694431717193117691985047460309094728834890896226457542401805926619131946716431024301837591072116316964484817604175323568157479) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d9aedd130e72ea83
  have hBridge5 : q11EdgeS000G003082P07AtanSeries.hi = N3.frac (8231354265202555341656485486428039899945748025704785704774736972448378971550542143303487188426635050601404054284738019258257583153742816326351089144548569) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_faf0ae52ea92db99
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (8231354263642062139319572865694431717193117691985047460309094728834890896226457542401805926619131946716431024301837591072116316964484817604175323568157479 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (8231354263642062139319572865694431717193117691985047460309094728834890896226457542401805926619131946716431024301837591072116316964484817604175323568157479 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G003082P07AtanSeries.lo) = N3.frac (8231354263642062139319572865694431717193117691985047460309094728834890896226457542401805926619131946716431024301837591072116316964484817604175323568157479) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (8231354265202555341656485486428039899945748025704785704774736972448378971550542143303487188426635050601404054284738019258257583153742816326351089144548569 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (8231354265202555341656485486428039899945748025704785704774736972448378971550542143303487188426635050601404054284738019258257583153742816326351089144548569 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G003082P07AtanSeries.hi) = N3.frac (8231354265202555341656485486428039899945748025704785704774736972448378971550542143303487188426635050601404054284738019258257583153742816326351089144548569) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G003082P07AtanShifted.lo = N3.frac (8231354263642062139319572865694431717193117691985047460309094728834890896226457542401805926619131946716431024301837591072116316964484817604175323568157479) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee41de0c3c28f6bd
  have hBridge17 : q11EdgeS000G003082P07AtanShifted.hi = N3.frac (8231354265202555341656485486428039899945748025704785704774736972448378971550542143303487188426635050601404054284738019258257583153742816326351089144548569) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ea83138e2702af55
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (8231354263642062139319572865694431717193117691985047460309094728834890896226457542401805926619131946716431024301837591072116316964484817604175323568157479 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (8231354263642062139319572865694431717193117691985047460309094728834890896226457542401805926619131946716431024301837591072116316964484817604175323568157479 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G003082P07AtanSeries.lo) = q11EdgeS000G003082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (8231354265202555341656485486428039899945748025704785704774736972448378971550542143303487188426635050601404054284738019258257583153742816326351089144548569 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (8231354265202555341656485486428039899945748025704785704774736972448378971550542143303487188426635050601404054284738019258257583153742816326351089144548569 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G003082P07AtanSeries.hi) = q11EdgeS000G003082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G003082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_321a76db54964cbc : q11EdgeS000G003082P07AtanPositive.lo = N3.frac (51248745511683044367022390371352111792079354673819304988763703903621357638045852230700886906681343120828682106503781132495624476994195263847876403378637650653944357537611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G003082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f4fcd183339642b : q11EdgeS000G003082P07AtanPositive.hi = N3.frac (51248745511712808412945925045537060079960885395315229177427091540147144081290822449710439456337731864750401605861970334675479539249115602150929922656817725881951929809077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G003082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P07AtanPositive_exact : atanP q11EdgeS000G003082P07AtanMagnitude = q11EdgeS000G003082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G003082P07AtanMagnitude q11EdgeS000G003082P07AtanReduced q11EdgeS000G003082P07AtanShifted q11EdgeS000G003082P07AtanPositive
    q11EdgeS000G003082P07AtanReduced_exact q11EdgeS000G003082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P07AtanMagnitude = N3.frac (800869256502955679987) (3842151981250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3842151981250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3842151981249999999 rfl
  have hInt7 : (1 : Int) * 3842151981250000000 < (800869256502955679987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 797027104521705679986 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G003082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G003082P07AtanShifted.lo = N3.frac (8231354263642062139319572865694431717193117691985047460309094728834890896226457542401805926619131946716431024301837591072116316964484817604175323568157479) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee41de0c3c28f6bd
  have hBridge24 : q11EdgeS000G003082P07AtanShifted.hi = N3.frac (8231354265202555341656485486428039899945748025704785704774736972448378971550542143303487188426635050601404054284738019258257583153742816326351089144548569) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ea83138e2702af55
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (8231354265202555341656485486428039899945748025704785704774736972448378971550542143303487188426635050601404054284738019258257583153742816326351089144548569 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (51248745511683044367022390371352111792079354673819304988763703903621357638045852230700886906681343120828682106503781132495624476994195263847876403378637650653944357537611 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082P07AtanShifted.hi) = N3.frac (51248745511683044367022390371352111792079354673819304988763703903621357638045852230700886906681343120828682106503781132495624476994195263847876403378637650653944357537611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (8231354263642062139319572865694431717193117691985047460309094728834890896226457542401805926619131946716431024301837591072116316964484817604175323568157479 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (51248745511712808412945925045537060079960885395315229177427091540147144081290822449710439456337731864750401605861970334675479539249115602150929922656817725881951929809077 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082P07AtanShifted.lo) = N3.frac (51248745511712808412945925045537060079960885395315229177427091540147144081290822449710439456337731864750401605861970334675479539249115602150929922656817725881951929809077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G003082P07AtanPositive.lo = N3.frac (51248745511683044367022390371352111792079354673819304988763703903621357638045852230700886906681343120828682106503781132495624476994195263847876403378637650653944357537611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_321a76db54964cbc
  have hBridge46 : q11EdgeS000G003082P07AtanPositive.hi = N3.frac (51248745511712808412945925045537060079960885395315229177427091540147144081290822449710439456337731864750401605861970334675479539249115602150929922656817725881951929809077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f4fcd183339642b
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (51248745511683044367022390371352111792079354673819304988763703903621357638045852230700886906681343120828682106503781132495624476994195263847876403378637650653944357537611 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (51248745511683044367022390371352111792079354673819304988763703903621357638045852230700886906681343120828682106503781132495624476994195263847876403378637650653944357537611 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082P07AtanShifted.hi) = q11EdgeS000G003082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (51248745511712808412945925045537060079960885395315229177427091540147144081290822449710439456337731864750401605861970334675479539249115602150929922656817725881951929809077 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (51248745511712808412945925045537060079960885395315229177427091540147144081290822449710439456337731864750401605861970334675479539249115602150929922656817725881951929809077 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082P07AtanShifted.lo) = q11EdgeS000G003082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G003082P07AtanValue_exact : atanI q11EdgeS000G003082P07AtanArgument = q11EdgeS000G003082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G003082P07AtanArgument q11EdgeS000G003082P07AtanMagnitude q11EdgeS000G003082P07AtanPositive q11EdgeS000G003082P07AtanValue
    q11EdgeS000G003082P07AtanMagnitude_exact q11EdgeS000G003082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P07AtanArgument = N3.frac (800869256502955679987) (3842151981250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3842151981250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3842151981249999999 rfl
  have hInt7 : (0 : Int) * 3842151981250000000 ≤ (800869256502955679987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800869256502955679987 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G003082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082P07AtanPositive.lo = N3.frac (51248745511683044367022390371352111792079354673819304988763703903621357638045852230700886906681343120828682106503781132495624476994195263847876403378637650653944357537611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_321a76db54964cbc
  have hBridge10 : q11EdgeS000G003082P07AtanPositive.hi = N3.frac (51248745511712808412945925045537060079960885395315229177427091540147144081290822449710439456337731864750401605861970334675479539249115602150929922656817725881951929809077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f4fcd183339642b
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1721833984703 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (51248745511683044367022390371352111792079354673819304988763703903621357638045852230700886906681343120828682106503781132495624476994195263847876403378637650653944357537611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25520401513408300765039540059432071582960350843912467854801838322511557517107120593172092339320701809919263344670756471069439647386799876860284577629191431109205752283136 rfl
  have hInt13 : (51248745511683044367022390371352111792079354673819304988763703903621357638045852230700886906681343120828682106503781132495624476994195263847876403378637650653944357537611 : Int) * 1099511627776 < ((1721833984703 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7205512889264308994980020019935649433463353205272957713884875916633139495288246355673100600314497222143434339661173438068120571254315075662616595414008568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS000G003082P07AtanPositive.lo) = N3.frac (1721833984703) 1099511627776 := root129_rdn_cert (1721833984703 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1721833984705 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (51248745511712808412945925045537060079960885395315229177427091540147144081290822449710439456337731864750401605861970334675479539249115602150929922656817725881951929809077 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25520401693320917845690278067070448805071965221500508257056009694197505532548096010433956706899335438058962624898033577593157661544661497134554477382731564562749170122751 rfl
  have hInt17 : (51248745511712808412945925045537060079960885395315229177427091540147144081290822449710439456337731864750401605861970334675479539249115602150929922656817725881951929809077 : Int) * 1099511627776 ≤ (1721833984705 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7205512709351691914329282012297272211351738827684917311630704544947191479847270938411236232735863594003735059433896331544402557096453455388346695660468435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS000G003082P07AtanPositive.hi) = N3.frac (1721833984705) 1099511627776 := root129_rup_cert (1721833984705 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G003082P07AtanValue.lo = N3.frac (1721833984703) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G003082P07AtanValue.hi = N3.frac (1721833984705) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721833984703 : Int) * 1099511627776 = (1721833984703 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G003082P07AtanPositive.lo) = q11EdgeS000G003082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721833984705 : Int) * 1099511627776 = (1721833984705 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G003082P07AtanPositive.hi) = q11EdgeS000G003082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G003082P07 : EV := ⟨⟨((-262243345511 : Rat) / 274877906944), ((-524486691021 : Rat) / 549755813888)⟩, ⟨((136312151999 : Rat) / 549755813888), ((272624303999 : Rat) / 1099511627776)⟩, ⟨((1721833984703 : Rat) / 1099511627776), ((1721833984705 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G003082P07AtU_exact : edge q11EdgeS000G003082P07U q11EdgeS000G003082Y = q11EdgeS000G003082P07 := by
  refine q11Edge082_exact q11EdgeS000G003082P07U q11EdgeS000G003082Y q11EdgeS000G003082P07LogArgument q11EdgeS000G003082P07AtanArgument q11EdgeS000G003082P07LogValue q11EdgeS000G003082P07AtanValue q11EdgeS000G003082P07
    q11EdgeS000G003082P07LogArgument_exact q11EdgeS000G003082P07AtanArgument_exact q11EdgeS000G003082P07LogValue_exact q11EdgeS000G003082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P07U = N3.frac (800869256502955679987) (625004503997054830625) := rfl
  have hBridge5 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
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
  have hInt17 : 0 < (625004503997054830625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625004503997054830624 rfl
  have hInt18 : (0 : Int) * 625004503997054830625 ≤ (800869256502955679987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800869256502955679987 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G003082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000007206395287729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000007206395287728 rfl
  have hInt22 : (0 : Int) * 1000007206395287729 ≤ (6147443170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147443170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G003082P07LogValue.lo = N3.frac (136312151999) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G003082P07LogValue.hi = N3.frac (272624303999) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (136312151999 : Int) * (549755813888 : Int) = (136312151999 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P07LogValue.lo) = N3.frac (136312151999) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (272624303999 : Int) * (1099511627776 : Int) = (272624303999 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P07LogValue.hi) = N3.frac (272624303999) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G003082P07AtanValue.lo = N3.frac (1721833984703) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G003082P07AtanValue.hi = N3.frac (1721833984705) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((136312151999 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-413443661889 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P07LogValue.lo) - (1 : Rat)) = N3.frac (-413443661889) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625004503997054830625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343599859778566627565208862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (800869256502955679987 : Int) * (-413443661889 : Int) * (343599859778566627565208862720000 : Int) = (-331114318102902822685697311915443 : Int) * 625004503997054830625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P07LogValue.lo) - (1 : Rat))) = N3.frac (-331114318102902822685697311915443) (343599859778566627565208862720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6147443170000000 : Int) * (1721833984703 : Int) * (8589996494464165689130221568 : Int) = (82694348196377670535234375 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G003082Y * q11EdgeS000G003082P07AtanValue.lo) = N3.frac (82694348196377670535234375) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343599859778566627565208862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343599859778566627565208862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-331114318102902822685697311915443 : Int) * 8589996494464165689130221568 + (82694348196377670535234375 : Int) * 343599859778566627565208862720000) * (343599859778566627565208862720000 : Int) = (-327806544175047715864287936915443 : Int) * 343599859778566627565208862720000 * 8589996494464165689130221568 := rfl
  have hBridge57 : ((q11EdgeS000G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P07AtanValue.lo)) = N3.frac (-327806544175047715864287936915443) (343599859778566627565208862720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((272624303999 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-826887323777 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P07LogValue.hi) - (1 : Rat)) = N3.frac (-826887323777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625004503997054830625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687199719557133255130417725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (800869256502955679987 : Int) * (-826887323777 : Int) * (687199719557133255130417725440000 : Int) = (-662228636205004776114891668150899 : Int) * 625004503997054830625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P07LogValue.hi) - (1 : Rat))) = N3.frac (-662228636205004776114891668150899) (687199719557133255130417725440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6147443170000000 : Int) * (1721833984705 : Int) * (8589996494464165689130221568 : Int) = (82694348196473724334765625 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G003082Y * q11EdgeS000G003082P07AtanValue.hi) = N3.frac (82694348196473724334765625) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687199719557133255130417725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687199719557133255130417725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-662228636205004776114891668150899 : Int) * 8589996494464165689130221568 + (82694348196473724334765625 : Int) * 687199719557133255130417725440000) * (687199719557133255130417725440000 : Int) = (-655613088349286878168110418150899 : Int) * 687199719557133255130417725440000 * 8589996494464165689130221568 := rfl
  have hBridge77 : ((q11EdgeS000G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P07AtanValue.hi)) = N3.frac (-655613088349286878168110418150899) (687199719557133255130417725440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343599859778566627565208862720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1048973382044 : Int) * 343599859778566627565208862720000 ≤ (-327806544175047715864287936915443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235235107254529651581775597535232 rfl
  have hInt80 : (-327806544175047715864287936915443 : Int) * 1099511627776 < ((-1048973382044 : Int)+1) * 343599859778566627565208862720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108364752524036975983433265184767 rfl
  have hBridge81 : (rdn ((q11EdgeS000G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P07AtanValue.lo))) = N3.frac (-1048973382044) 1099511627776 := root129_rdn_cert (-1048973382044 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687199719557133255130417725440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1048973382042 : Int)-1) * 687199719557133255130417725440000 < (-655613088349286878168110418150899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 672284536363379662953224786149375 rfl
  have hInt84 : (-655613088349286878168110418150899 : Int) * 1099511627776 ≤ (-1048973382042 : Int) * 687199719557133255130417725440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14915183193753592177192939290624 rfl
  have hBridge85 : (rup ((q11EdgeS000G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P07AtanValue.hi))) = N3.frac (-1048973382042) 1099511627776 := root129_rup_cert (-1048973382042 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G003082P07.g.lo = N3.frac (-262243345511) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1048973382044 : Int) * 274877906944 = (-262243345511 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P07AtanValue.lo))) = q11EdgeS000G003082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G003082P07.g.hi = N3.frac (-524486691021) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1048973382042 : Int) * 549755813888 = (-524486691021 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P07AtanValue.hi))) = q11EdgeS000G003082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G003082P07.l.lo = N3.frac (136312151999) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (136312151999 : Int) * 549755813888 = (136312151999 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P07LogValue.lo) = q11EdgeS000G003082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G003082P07.l.hi = N3.frac (272624303999) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (272624303999 : Int) * 1099511627776 = (272624303999 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P07LogValue.hi) = q11EdgeS000G003082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G003082P07.a.lo = N3.frac (1721833984703) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1721833984703 : Int) * 1099511627776 = (1721833984703 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G003082P07AtanValue.lo = q11EdgeS000G003082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G003082P07.a.hi = N3.frac (1721833984705) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1721833984705 : Int) * 1099511627776 = (1721833984705 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G003082P07AtanValue.hi = q11EdgeS000G003082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G003082P07_exact : edge (q11EdgeS000G003082X - pinnedEdge 7) q11EdgeS000G003082Y = q11EdgeS000G003082P07 := by
  rw [q11EdgeS000G003082P07U_exact]
  exact q11EdgeS000G003082P07AtU_exact

end Li2Lean.P0.Q11Data
end
