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
def q11EdgeS004G002082P07U : Rat := ((29764801446302468267 : Rat) / 26780268627429055625)
def q11EdgeS004G002082P07LogArgument : Rat := ((1119341072865327271814595415216541983289 : Rat) / 717182787757260914916034842479344140625)
def q11EdgeS004G002082P07AtanArgument : Rat := ((29764801446302468267 : Rat) / 15277358008750000000)
theorem q11EdgeS004G002082P07U_exact : q11EdgeS004G002082X - pinnedEdge 7 = q11EdgeS004G002082P07U := by
  have hBridge1 : q11EdgeS004G002082X = N3.frac (479140829217281246761) (214242149019432445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26780268627429055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479140829217281246761 : Int) * 32 - (36 : Int) * 214242149019432445000) * (26780268627429055625 : Int) = (29764801446302468267 : Int) * 214242149019432445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G002082X - pinnedEdge 7) = N3.frac (29764801446302468267) (26780268627429055625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G002082P07U = N3.frac (29764801446302468267) (26780268627429055625) := rfl
  have hInt9 : (26780268627429055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (26780268627429055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29764801446302468267 : Int) * 26780268627429055625 = (29764801446302468267 : Int) * 26780268627429055625 := rfl
  have hBridge12 : (q11EdgeS004G002082X - pinnedEdge 7) = q11EdgeS004G002082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G002082P07LogArgument_exact : q11EdgeS004G002082P07U ^ 2 + q11EdgeS004G002082Y ^ 2 = q11EdgeS004G002082P07LogArgument := by
  have hBridge1 : q11EdgeS004G002082P07U = N3.frac (29764801446302468267) (26780268627429055625) := rfl
  have hInt2 : (26780268627429055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (26780268627429055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (717182787757260914916034842479344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29764801446302468267 : Int) * (29764801446302468267 : Int) * (717182787757260914916034842479344140625 : Int) = (885943405137809506738032915216541983289 : Int) * 26780268627429055625 * 26780268627429055625 := rfl
  have hBridge6 : (q11EdgeS004G002082P07U * q11EdgeS004G002082P07U) = N3.frac (885943405137809506738032915216541983289) (717182787757260914916034842479344140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P07U ^ 2) = (q11EdgeS004G002082P07U * q11EdgeS004G002082P07U) := pow_two q11EdgeS004G002082P07U
  have hBridge8 : (q11EdgeS004G002082P07U ^ 2) = N3.frac (885943405137809506738032915216541983289) (717182787757260914916034842479344140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt10 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24443772814000000 : Int) * (24443772814000000 : Int) * (1835987936658587942185049196747121 : Int) = (597498029382445478596000000000000 : Int) * 42848429803886489 * 42848429803886489 := rfl
  have hBridge14 : (q11EdgeS004G002082Y * q11EdgeS004G002082Y) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G002082Y ^ 2) = (q11EdgeS004G002082Y * q11EdgeS004G002082Y) := pow_two q11EdgeS004G002082Y
  have hBridge16 : (q11EdgeS004G002082Y ^ 2) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := hBridge15.trans hBridge14
  have hInt17 : (717182787757260914916034842479344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (717182787757260914916034842479344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((885943405137809506738032915216541983289 : Int) * 1835987936658587942185049196747121 + (597498029382445478596000000000000 : Int) * 717182787757260914916034842479344140625) * (717182787757260914916034842479344140625 : Int) = (1119341072865327271814595415216541983289 : Int) * 717182787757260914916034842479344140625 * 1835987936658587942185049196747121 := rfl
  have hBridge21 : ((q11EdgeS004G002082P07U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = N3.frac (1119341072865327271814595415216541983289) (717182787757260914916034842479344140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G002082P07LogArgument = N3.frac (1119341072865327271814595415216541983289) (717182787757260914916034842479344140625) := rfl
  have hInt23 : (717182787757260914916034842479344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (717182787757260914916034842479344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1119341072865327271814595415216541983289 : Int) * 717182787757260914916034842479344140625 = (1119341072865327271814595415216541983289 : Int) * 717182787757260914916034842479344140625 := rfl
  have hBridge26 : ((q11EdgeS004G002082P07U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = q11EdgeS004G002082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G002082P07AtanArgument_exact : q11EdgeS004G002082P07U / q11EdgeS004G002082Y = q11EdgeS004G002082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G002082P07U = N3.frac (29764801446302468267) (26780268627429055625) := rfl
  have hBridge2 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt3 : (26780268627429055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15277358008750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24443772814000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29764801446302468267 : Int) * 42848429803886489 * (15277358008750000000 : Int) = (29764801446302468267 : Int) * 26780268627429055625 * (24443772814000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G002082P07U / q11EdgeS004G002082Y) = N3.frac (29764801446302468267) (15277358008750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G002082P07AtanArgument = N3.frac (29764801446302468267) (15277358008750000000) := rfl
  have hInt10 : (15277358008750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15277358008750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29764801446302468267 : Int) * 15277358008750000000 = (29764801446302468267 : Int) * 15277358008750000000 := rfl
  have hBridge13 : (q11EdgeS004G002082P07U / q11EdgeS004G002082Y) = q11EdgeS004G002082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G002082P07LogK : Int := 1
def q11EdgeS004G002082P07LogDown : Rat := ((214507470423 : Rat) / 274877906944)
def q11EdgeS004G002082P07LogUp : Rat := ((858029881693 : Rat) / 1099511627776)
def q11EdgeS004G002082P07LogY : Rat := ((-60370436521 : Rat) / 489385377367)
theorem q11EdgeS004G002082P07LogK_exact : logRed q11EdgeS004G002082P07LogArgument = q11EdgeS004G002082P07LogK := by
  have hBridge1 : q11EdgeS004G002082P07LogArgument = N3.frac (1119341072865327271814595415216541983289) (717182787757260914916034842479344140625) := rfl
  have hInt2 : (717182787757260914916034842479344140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (339399131681947115970689088194330231109 : Int) * 1119341072865327271814595415216541983289 + (-529716265743697705992967994022363256220 : Int) * 717182787757260914916034842479344140625 = 1 := rfl
  have hBridge4 : q11EdgeS004G002082P07LogArgument.num = (1119341072865327271814595415216541983289 : Int) ∧ q11EdgeS004G002082P07LogArgument.den = (717182787757260914916034842479344140625 : Nat) := N3.canonical hInt2 (339399131681947115970689088194330231109) (-529716265743697705992967994022363256220) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1119341072865327271814595415216541983289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1119341072865327271814595415216541983289 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1119341072865327271814595415216541983289 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 129 ≤ 717182787757260914916034842479344140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (717182787757260914916034842479344140625 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 717182787757260914916034842479344140625 = 129 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (717182787757260914916034842479344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (717182787757260914916034842479344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1119341072865327271814595415216541983289 : Int) * 1 * (717182787757260914916034842479344140625 : Int) = (1119341072865327271814595415216541983289 : Int) * 717182787757260914916034842479344140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G002082P07LogArgument / pow2z (0 : Int)) = N3.frac (1119341072865327271814595415216541983289) (717182787757260914916034842479344140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (717182787757260914916034842479344140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 717182787757260914916034842479344140624 rfl
  have hInt41 : (4 : Int) * 717182787757260914916034842479344140625 < (1119341072865327271814595415216541983289 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489292067566938155779646875732249387366 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G002082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 129 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G002082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G002082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1119341072865327271814595415216541983289 : Int) - (Nat.log2 717182787757260914916034842479344140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G002082P07LogArgument (0) he hBridge42
theorem q11EdgeS004G002082P07LogDown_exact : rdn (q11EdgeS004G002082P07LogArgument / pow2z q11EdgeS004G002082P07LogK) = q11EdgeS004G002082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G002082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G002082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P07LogArgument = N3.frac (1119341072865327271814595415216541983289) (717182787757260914916034842479344140625) := rfl
  have hInt10 : (717182787757260914916034842479344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1434365575514521829832069684958688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1119341072865327271814595415216541983289 : Int) * 1 * (1434365575514521829832069684958688281250 : Int) = (1119341072865327271814595415216541983289 : Int) * 717182787757260914916034842479344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P07LogArgument / pow2z q11EdgeS004G002082P07LogK) = N3.frac (1119341072865327271814595415216541983289) (1434365575514521829832069684958688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1434365575514521829832069684958688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (858029881692 : Int) * 1434365575514521829832069684958688281250 ≤ (1119341072865327271814595415216541983289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 887555385068902247003657699487458360264 rfl
  have hInt18 : (1119341072865327271814595415216541983289 : Int) * 1099511627776 < ((858029881692 : Int)+1) * 1434365575514521829832069684958688281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546810190445619582828411985471229920985 rfl
  have hBridge19 : (rdn (q11EdgeS004G002082P07LogArgument / pow2z q11EdgeS004G002082P07LogK)) = N3.frac (858029881692) 1099511627776 := root129_rdn_cert (858029881692 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082P07LogDown = N3.frac (214507470423) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (858029881692 : Int) * 274877906944 = (214507470423 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G002082P07LogArgument / pow2z q11EdgeS004G002082P07LogK)) = q11EdgeS004G002082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082P07LogUp_exact : rup (q11EdgeS004G002082P07LogArgument / pow2z q11EdgeS004G002082P07LogK) = q11EdgeS004G002082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G002082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G002082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P07LogArgument = N3.frac (1119341072865327271814595415216541983289) (717182787757260914916034842479344140625) := rfl
  have hInt10 : (717182787757260914916034842479344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1434365575514521829832069684958688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1119341072865327271814595415216541983289 : Int) * 1 * (1434365575514521829832069684958688281250 : Int) = (1119341072865327271814595415216541983289 : Int) * 717182787757260914916034842479344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P07LogArgument / pow2z q11EdgeS004G002082P07LogK) = N3.frac (1119341072865327271814595415216541983289) (1434365575514521829832069684958688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1434365575514521829832069684958688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((858029881693 : Int)-1) * 1434365575514521829832069684958688281250 < (1119341072865327271814595415216541983289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 887555385068902247003657699487458360263 rfl
  have hInt18 : (1119341072865327271814595415216541983289 : Int) * 1099511627776 ≤ (858029881693 : Int) * 1434365575514521829832069684958688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 546810190445619582828411985471229920986 rfl
  have hBridge19 : (rup (q11EdgeS004G002082P07LogArgument / pow2z q11EdgeS004G002082P07LogK)) = N3.frac (858029881693) 1099511627776 := root129_rup_cert (858029881693 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082P07LogUp = N3.frac (858029881693) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (858029881693 : Int) * 1099511627776 = (858029881693 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G002082P07LogArgument / pow2z q11EdgeS004G002082P07LogK)) = q11EdgeS004G002082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082P07LogY_exact : logCoordinate q11EdgeS004G002082P07LogDown = q11EdgeS004G002082P07LogY := by
  have hBridge1 : q11EdgeS004G002082P07LogDown = N3.frac (214507470423) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((214507470423 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-60370436521 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G002082P07LogDown - (1 : Rat)) = N3.frac (-60370436521) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((214507470423 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (489385377367 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G002082P07LogDown + (1 : Rat)) = N3.frac (489385377367) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-60370436521 : Int) * 274877906944 * (489385377367 : Int) = (-60370436521 : Int) * 274877906944 * (489385377367 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G002082P07LogDown - (1 : Rat)) / (q11EdgeS004G002082P07LogDown + (1 : Rat))) = N3.frac (-60370436521) (489385377367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G002082P07LogDown = ((q11EdgeS004G002082P07LogDown - (1 : Rat)) / (q11EdgeS004G002082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G002082P07LogDown = N3.frac (-60370436521) (489385377367) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G002082P07LogY = N3.frac (-60370436521) (489385377367) := rfl
  have hInt23 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-60370436521 : Int) * 489385377367 = (-60370436521 : Int) * 489385377367 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G002082P07LogDown = q11EdgeS004G002082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G002082P07LogH0 : Rat := ((2744294817286611583939656577044940318274675197637225020493753622947080081403437762148586805095455693286706580860750523692 : Rat) / 2730317329848185889277360408894639958467037360304940938367389566328956686786565558793965809264269739433813361205059085785)
def q11EdgeS004G002082P07LogH1 : Rat := ((3835133430778330131812046129357030951013595579126113834756958103264458897068569968211449365285027 : Rat) / 11400165293326097813545980903840272691975284426642631419979363116662064740723418309972456102149065)
def q11EdgeS004G002082P07LogH2 : Rat := ((9624768985719447593387612183781976984066729973866174690057293615928228192 : Rat) / 47600243127191117518146672657669694144335509656720806783153367573012134585)
def q11EdgeS004G002082P07LogH3 : Rat := ((5746620147102895821040118073551266083825020431055 : Rat) / 39750005152892712008228572147866904317244651789653)
def q11EdgeS004G002082P07LogH4 : Rat := ((2667279829838675769630548 : Rat) / 23710306710483458589416211)
def q11EdgeS004G002082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082P07LogP1 : Rat := ((3644589605736090583441 : Rat) / 239498047580640995852689)
def q11EdgeS004G002082P07LogP2 : Rat := ((13283033394239552203036736808640511783400481 : Rat) / 57359314794938978366852196461568404498188530721)
def q11EdgeS004G002082P07LogP3 : Rat := ((48411205441290854640074618955543971917090359293272100478250035121 : Rat) / 13737443903951260466997596726600200330255558342487967325585387466958769)
def q11EdgeS004G002082P07LogP4 : Rat := ((176438976152483119061143871733901565496201565655956205690846583459884160687895631031361 : Rat) / 3290090993744905573894943983792286491190558276087339515145559341028012912185690709948760779841)
def q11EdgeS004G002082P07LogP5 : Rat := ((643047658532057939566036298821451832398132164819785278729131773051378612639461698440841420554794383058293201 : Rat) / 787970369364555812201258415265408357421944404128410083222911851754388654195257015524954057507725754526353062396842449)
def q11EdgeS004G002082P07LogP6 : Rat := ((2343644812278869251949325576074917076913701409314955776589045391178343036373863802780305847392928702685781356741944293237733484641 : Rat) / 188717365014207648014947032211045845701942374320372172676557344650763816211944619630518041470065286212193621114025467274918253867697945995361)
theorem q11EdgeS004G002082P07LogH6_exact : hsum (q11EdgeS004G002082P07LogY ^ 2) 6 0 = q11EdgeS004G002082P07LogH6 := by
  have hBridge1 : q11EdgeS004G002082P07LogY = N3.frac (-60370436521) (489385377367) := rfl
  have hInt2 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60370436521 : Int) * (-60370436521 : Int) * (239498047580640995852689 : Int) = (3644589605736090583441 : Int) * 489385377367 * 489385377367 := rfl
  have hBridge6 : (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) = N3.frac (3644589605736090583441) (239498047580640995852689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P07LogY ^ 2) = (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) := pow_two q11EdgeS004G002082P07LogY
  have hBridge8 : (q11EdgeS004G002082P07LogY ^ 2) = N3.frac (3644589605736090583441) (239498047580640995852689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G002082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G002082P07LogH5_exact : hsum (q11EdgeS004G002082P07LogY ^ 2) 5 1 = q11EdgeS004G002082P07LogH5 := by
  have hBridge1 : q11EdgeS004G002082P07LogY = N3.frac (-60370436521) (489385377367) := rfl
  have hInt2 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60370436521 : Int) * (-60370436521 : Int) * (239498047580640995852689 : Int) = (3644589605736090583441 : Int) * 489385377367 * 489385377367 := rfl
  have hBridge6 : (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) = N3.frac (3644589605736090583441) (239498047580640995852689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P07LogY ^ 2) = (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) := pow_two q11EdgeS004G002082P07LogY
  have hBridge8 : (q11EdgeS004G002082P07LogY ^ 2) = N3.frac (3644589605736090583441) (239498047580640995852689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3644589605736090583441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 239498047580640995852689 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G002082P07LogY ^ 2) * q11EdgeS004G002082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082P07LogY ^ 2) * q11EdgeS004G002082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082P07LogY ^ 2) * q11EdgeS004G002082P07LogH6)) = q11EdgeS004G002082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P07LogY ^ 2) 5 0 q11EdgeS004G002082P07LogH6 q11EdgeS004G002082P07LogH5 q11EdgeS004G002082P07LogH6_exact hBridge32
theorem q11EdgeS004G002082P07LogH4_exact : hsum (q11EdgeS004G002082P07LogY ^ 2) 4 2 = q11EdgeS004G002082P07LogH4 := by
  have hBridge1 : q11EdgeS004G002082P07LogY = N3.frac (-60370436521) (489385377367) := rfl
  have hInt2 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60370436521 : Int) * (-60370436521 : Int) * (239498047580640995852689 : Int) = (3644589605736090583441 : Int) * 489385377367 * 489385377367 := rfl
  have hBridge6 : (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) = N3.frac (3644589605736090583441) (239498047580640995852689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P07LogY ^ 2) = (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) := pow_two q11EdgeS004G002082P07LogY
  have hBridge8 : (q11EdgeS004G002082P07LogY ^ 2) = N3.frac (3644589605736090583441) (239498047580640995852689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P07LogH4 = N3.frac (2667279829838675769630548) (23710306710483458589416211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2634478523387050954379579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3644589605736090583441 : Int) * (1 : Int) * (2634478523387050954379579 : Int) = (3644589605736090583441 : Int) * 239498047580640995852689 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G002082P07LogY ^ 2) * q11EdgeS004G002082P07LogH5) = N3.frac (3644589605736090583441) (2634478523387050954379579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2634478523387050954379579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23710306710483458589416211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2634478523387050954379579 + (3644589605736090583441 : Int) * 9) * (23710306710483458589416211 : Int) = (2667279829838675769630548 : Int) * 9 * 2634478523387050954379579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082P07LogY ^ 2) * q11EdgeS004G002082P07LogH5)) = N3.frac (2667279829838675769630548) (23710306710483458589416211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23710306710483458589416211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23710306710483458589416211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2667279829838675769630548 : Int) * 23710306710483458589416211 = (2667279829838675769630548 : Int) * 23710306710483458589416211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082P07LogY ^ 2) * q11EdgeS004G002082P07LogH5)) = q11EdgeS004G002082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P07LogY ^ 2) 4 1 q11EdgeS004G002082P07LogH5 q11EdgeS004G002082P07LogH4 q11EdgeS004G002082P07LogH5_exact hBridge32
theorem q11EdgeS004G002082P07LogH3_exact : hsum (q11EdgeS004G002082P07LogY ^ 2) 3 3 = q11EdgeS004G002082P07LogH3 := by
  have hBridge1 : q11EdgeS004G002082P07LogY = N3.frac (-60370436521) (489385377367) := rfl
  have hInt2 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60370436521 : Int) * (-60370436521 : Int) * (239498047580640995852689 : Int) = (3644589605736090583441 : Int) * 489385377367 * 489385377367 := rfl
  have hBridge6 : (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) = N3.frac (3644589605736090583441) (239498047580640995852689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P07LogY ^ 2) = (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) := pow_two q11EdgeS004G002082P07LogY
  have hBridge8 : (q11EdgeS004G002082P07LogY ^ 2) = N3.frac (3644589605736090583441) (239498047580640995852689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P07LogH3 = N3.frac (5746620147102895821040118073551266083825020431055) (39750005152892712008228572147866904317244651789653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P07LogH4 = N3.frac (2667279829838675769630548) (23710306710483458589416211) := rfl
  have hInt19 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23710306710483458589416211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5678572164698958858318367449695272045320664541379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3644589605736090583441 : Int) * (2667279829838675769630548 : Int) * (5678572164698958858318367449695272045320664541379 : Int) = (9721140343419566103107231979427719786336555668 : Int) * 239498047580640995852689 * 23710306710483458589416211 := rfl
  have hBridge23 : ((q11EdgeS004G002082P07LogY ^ 2) * q11EdgeS004G002082P07LogH4) = N3.frac (9721140343419566103107231979427719786336555668) (5678572164698958858318367449695272045320664541379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5678572164698958858318367449695272045320664541379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39750005152892712008228572147866904317244651789653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5678572164698958858318367449695272045320664541379 + (9721140343419566103107231979427719786336555668 : Int) * 7) * (39750005152892712008228572147866904317244651789653 : Int) = (5746620147102895821040118073551266083825020431055 : Int) * 7 * 5678572164698958858318367449695272045320664541379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082P07LogY ^ 2) * q11EdgeS004G002082P07LogH4)) = N3.frac (5746620147102895821040118073551266083825020431055) (39750005152892712008228572147866904317244651789653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39750005152892712008228572147866904317244651789653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39750005152892712008228572147866904317244651789653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5746620147102895821040118073551266083825020431055 : Int) * 39750005152892712008228572147866904317244651789653 = (5746620147102895821040118073551266083825020431055 : Int) * 39750005152892712008228572147866904317244651789653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082P07LogY ^ 2) * q11EdgeS004G002082P07LogH4)) = q11EdgeS004G002082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P07LogY ^ 2) 3 2 q11EdgeS004G002082P07LogH4 q11EdgeS004G002082P07LogH3 q11EdgeS004G002082P07LogH4_exact hBridge32
theorem q11EdgeS004G002082P07LogH2_exact : hsum (q11EdgeS004G002082P07LogY ^ 2) 2 4 = q11EdgeS004G002082P07LogH2 := by
  have hBridge1 : q11EdgeS004G002082P07LogY = N3.frac (-60370436521) (489385377367) := rfl
  have hInt2 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60370436521 : Int) * (-60370436521 : Int) * (239498047580640995852689 : Int) = (3644589605736090583441 : Int) * 489385377367 * 489385377367 := rfl
  have hBridge6 : (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) = N3.frac (3644589605736090583441) (239498047580640995852689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P07LogY ^ 2) = (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) := pow_two q11EdgeS004G002082P07LogY
  have hBridge8 : (q11EdgeS004G002082P07LogY ^ 2) = N3.frac (3644589605736090583441) (239498047580640995852689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P07LogH2 = N3.frac (9624768985719447593387612183781976984066729973866174690057293615928228192) (47600243127191117518146672657669694144335509656720806783153367573012134585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P07LogH3 = N3.frac (5746620147102895821040118073551266083825020431055) (39750005152892712008228572147866904317244651789653) := rfl
  have hInt19 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39750005152892712008228572147866904317244651789653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9520048625438223503629334531533938828867101931344161356630673514602426917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3644589605736090583441 : Int) * (5746620147102895821040118073551266083825020431055 : Int) * (9520048625438223503629334531533938828867101931344161356630673514602426917 : Int) = (20944072056244817951655530449607631039925608504402666685324020265160255 : Int) * 239498047580640995852689 * 39750005152892712008228572147866904317244651789653 := rfl
  have hBridge23 : ((q11EdgeS004G002082P07LogY ^ 2) * q11EdgeS004G002082P07LogH3) = N3.frac (20944072056244817951655530449607631039925608504402666685324020265160255) (9520048625438223503629334531533938828867101931344161356630673514602426917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9520048625438223503629334531533938828867101931344161356630673514602426917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47600243127191117518146672657669694144335509656720806783153367573012134585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9520048625438223503629334531533938828867101931344161356630673514602426917 + (20944072056244817951655530449607631039925608504402666685324020265160255 : Int) * 5) * (47600243127191117518146672657669694144335509656720806783153367573012134585 : Int) = (9624768985719447593387612183781976984066729973866174690057293615928228192 : Int) * 5 * 9520048625438223503629334531533938828867101931344161356630673514602426917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082P07LogY ^ 2) * q11EdgeS004G002082P07LogH3)) = N3.frac (9624768985719447593387612183781976984066729973866174690057293615928228192) (47600243127191117518146672657669694144335509656720806783153367573012134585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47600243127191117518146672657669694144335509656720806783153367573012134585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47600243127191117518146672657669694144335509656720806783153367573012134585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9624768985719447593387612183781976984066729973866174690057293615928228192 : Int) * 47600243127191117518146672657669694144335509656720806783153367573012134585 = (9624768985719447593387612183781976984066729973866174690057293615928228192 : Int) * 47600243127191117518146672657669694144335509656720806783153367573012134585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082P07LogY ^ 2) * q11EdgeS004G002082P07LogH3)) = q11EdgeS004G002082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P07LogY ^ 2) 2 3 q11EdgeS004G002082P07LogH3 q11EdgeS004G002082P07LogH2 q11EdgeS004G002082P07LogH3_exact hBridge32
theorem q11EdgeS004G002082P07LogH1_exact : hsum (q11EdgeS004G002082P07LogY ^ 2) 1 5 = q11EdgeS004G002082P07LogH1 := by
  have hBridge1 : q11EdgeS004G002082P07LogY = N3.frac (-60370436521) (489385377367) := rfl
  have hInt2 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60370436521 : Int) * (-60370436521 : Int) * (239498047580640995852689 : Int) = (3644589605736090583441 : Int) * 489385377367 * 489385377367 := rfl
  have hBridge6 : (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) = N3.frac (3644589605736090583441) (239498047580640995852689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P07LogY ^ 2) = (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) := pow_two q11EdgeS004G002082P07LogY
  have hBridge8 : (q11EdgeS004G002082P07LogY ^ 2) = N3.frac (3644589605736090583441) (239498047580640995852689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P07LogH1 = N3.frac (3835133430778330131812046129357030951013595579126113834756958103264458897068569968211449365285027) (11400165293326097813545980903840272691975284426642631419979363116662064740723418309972456102149065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P07LogH2 = N3.frac (9624768985719447593387612183781976984066729973866174690057293615928228192) (47600243127191117518146672657669694144335509656720806783153367573012134585) := rfl
  have hInt19 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47600243127191117518146672657669694144335509656720806783153367573012134585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11400165293326097813545980903840272691975284426642631419979363116662064740723418309972456102149065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3644589605736090583441 : Int) * (9624768985719447593387612183781976984066729973866174690057293615928228192 : Int) * (11400165293326097813545980903840272691975284426642631419979363116662064740723418309972456102149065 : Int) = (35078333002964193963385828076940053688500770245236694763837064377103983494097198220630664568672 : Int) * 239498047580640995852689 * 47600243127191117518146672657669694144335509656720806783153367573012134585 := rfl
  have hBridge23 : ((q11EdgeS004G002082P07LogY ^ 2) * q11EdgeS004G002082P07LogH2) = N3.frac (35078333002964193963385828076940053688500770245236694763837064377103983494097198220630664568672) (11400165293326097813545980903840272691975284426642631419979363116662064740723418309972456102149065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11400165293326097813545980903840272691975284426642631419979363116662064740723418309972456102149065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11400165293326097813545980903840272691975284426642631419979363116662064740723418309972456102149065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11400165293326097813545980903840272691975284426642631419979363116662064740723418309972456102149065 + (35078333002964193963385828076940053688500770245236694763837064377103983494097198220630664568672 : Int) * 3) * (11400165293326097813545980903840272691975284426642631419979363116662064740723418309972456102149065 : Int) = (3835133430778330131812046129357030951013595579126113834756958103264458897068569968211449365285027 : Int) * 3 * 11400165293326097813545980903840272691975284426642631419979363116662064740723418309972456102149065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082P07LogY ^ 2) * q11EdgeS004G002082P07LogH2)) = N3.frac (3835133430778330131812046129357030951013595579126113834756958103264458897068569968211449365285027) (11400165293326097813545980903840272691975284426642631419979363116662064740723418309972456102149065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11400165293326097813545980903840272691975284426642631419979363116662064740723418309972456102149065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11400165293326097813545980903840272691975284426642631419979363116662064740723418309972456102149065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3835133430778330131812046129357030951013595579126113834756958103264458897068569968211449365285027 : Int) * 11400165293326097813545980903840272691975284426642631419979363116662064740723418309972456102149065 = (3835133430778330131812046129357030951013595579126113834756958103264458897068569968211449365285027 : Int) * 11400165293326097813545980903840272691975284426642631419979363116662064740723418309972456102149065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082P07LogY ^ 2) * q11EdgeS004G002082P07LogH2)) = q11EdgeS004G002082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P07LogY ^ 2) 1 4 q11EdgeS004G002082P07LogH2 q11EdgeS004G002082P07LogH1 q11EdgeS004G002082P07LogH2_exact hBridge32
theorem q11EdgeS004G002082P07LogH0_exact : hsum (q11EdgeS004G002082P07LogY ^ 2) 0 6 = q11EdgeS004G002082P07LogH0 := by
  have hBridge1 : q11EdgeS004G002082P07LogY = N3.frac (-60370436521) (489385377367) := rfl
  have hInt2 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60370436521 : Int) * (-60370436521 : Int) * (239498047580640995852689 : Int) = (3644589605736090583441 : Int) * 489385377367 * 489385377367 := rfl
  have hBridge6 : (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) = N3.frac (3644589605736090583441) (239498047580640995852689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P07LogY ^ 2) = (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) := pow_two q11EdgeS004G002082P07LogY
  have hBridge8 : (q11EdgeS004G002082P07LogY ^ 2) = N3.frac (3644589605736090583441) (239498047580640995852689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P07LogH0 = N3.frac (2744294817286611583939656577044940318274675197637225020493753622947080081403437762148586805095455693286706580860750523692) (2730317329848185889277360408894639958467037360304940938367389566328956686786565558793965809264269739433813361205059085785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P07LogH1 = N3.frac (3835133430778330131812046129357030951013595579126113834756958103264458897068569968211449365285027) (11400165293326097813545980903840272691975284426642631419979363116662064740723418309972456102149065) := rfl
  have hInt19 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11400165293326097813545980903840272691975284426642631419979363116662064740723418309972456102149065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2730317329848185889277360408894639958467037360304940938367389566328956686786565558793965809264269739433813361205059085785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3644589605736090583441 : Int) * (3835133430778330131812046129357030951013595579126113834756958103264458897068569968211449365285027 : Int) * (2730317329848185889277360408894639958467037360304940938367389566328956686786565558793965809264269739433813361205059085785 : Int) = (13977487438425694662296168150300359807637837332284082126364056618123394616872203354620995831185953852893219655691437907 : Int) * 239498047580640995852689 * 11400165293326097813545980903840272691975284426642631419979363116662064740723418309972456102149065 := rfl
  have hBridge23 : ((q11EdgeS004G002082P07LogY ^ 2) * q11EdgeS004G002082P07LogH1) = N3.frac (13977487438425694662296168150300359807637837332284082126364056618123394616872203354620995831185953852893219655691437907) (2730317329848185889277360408894639958467037360304940938367389566328956686786565558793965809264269739433813361205059085785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2730317329848185889277360408894639958467037360304940938367389566328956686786565558793965809264269739433813361205059085785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2730317329848185889277360408894639958467037360304940938367389566328956686786565558793965809264269739433813361205059085785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2730317329848185889277360408894639958467037360304940938367389566328956686786565558793965809264269739433813361205059085785 + (13977487438425694662296168150300359807637837332284082126364056618123394616872203354620995831185953852893219655691437907 : Int) * 1) * (2730317329848185889277360408894639958467037360304940938367389566328956686786565558793965809264269739433813361205059085785 : Int) = (2744294817286611583939656577044940318274675197637225020493753622947080081403437762148586805095455693286706580860750523692 : Int) * 1 * 2730317329848185889277360408894639958467037360304940938367389566328956686786565558793965809264269739433813361205059085785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082P07LogY ^ 2) * q11EdgeS004G002082P07LogH1)) = N3.frac (2744294817286611583939656577044940318274675197637225020493753622947080081403437762148586805095455693286706580860750523692) (2730317329848185889277360408894639958467037360304940938367389566328956686786565558793965809264269739433813361205059085785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2730317329848185889277360408894639958467037360304940938367389566328956686786565558793965809264269739433813361205059085785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2730317329848185889277360408894639958467037360304940938367389566328956686786565558793965809264269739433813361205059085785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2744294817286611583939656577044940318274675197637225020493753622947080081403437762148586805095455693286706580860750523692 : Int) * 2730317329848185889277360408894639958467037360304940938367389566328956686786565558793965809264269739433813361205059085785 = (2744294817286611583939656577044940318274675197637225020493753622947080081403437762148586805095455693286706580860750523692 : Int) * 2730317329848185889277360408894639958467037360304940938367389566328956686786565558793965809264269739433813361205059085785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082P07LogY ^ 2) * q11EdgeS004G002082P07LogH1)) = q11EdgeS004G002082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P07LogY ^ 2) 0 5 q11EdgeS004G002082P07LogH1 q11EdgeS004G002082P07LogH0 q11EdgeS004G002082P07LogH1_exact hBridge32
theorem q11EdgeS004G002082P07LogP0_exact : (q11EdgeS004G002082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G002082P07LogP0 := by
  have hBridge1 : q11EdgeS004G002082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G002082P07LogP1_exact : (q11EdgeS004G002082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G002082P07LogP1 := by
  have hBridge1 : q11EdgeS004G002082P07LogP1 = N3.frac (3644589605736090583441) (239498047580640995852689) := rfl
  have hBridge2 : q11EdgeS004G002082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082P07LogY = N3.frac (-60370436521) (489385377367) := rfl
  have hInt4 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60370436521 : Int) * (-60370436521 : Int) * (239498047580640995852689 : Int) = (3644589605736090583441 : Int) * 489385377367 * 489385377367 := rfl
  have hBridge8 : (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) = N3.frac (3644589605736090583441) (239498047580640995852689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P07LogY ^ 2) = (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) := pow_two q11EdgeS004G002082P07LogY
  have hBridge10 : (q11EdgeS004G002082P07LogY ^ 2) = N3.frac (3644589605736090583441) (239498047580640995852689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3644589605736090583441 : Int) * (239498047580640995852689 : Int) = (3644589605736090583441 : Int) * 1 * 239498047580640995852689 := rfl
  have hBridge15 : (q11EdgeS004G002082P07LogP0 * (q11EdgeS004G002082P07LogY ^ 2)) = N3.frac (3644589605736090583441) (239498047580640995852689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3644589605736090583441 : Int) * 239498047580640995852689 = (3644589605736090583441 : Int) * 239498047580640995852689 := rfl
  have hBridge19 : (q11EdgeS004G002082P07LogP0 * (q11EdgeS004G002082P07LogY ^ 2)) = q11EdgeS004G002082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P07LogY ^ 2) 0 q11EdgeS004G002082P07LogP0 q11EdgeS004G002082P07LogP1 q11EdgeS004G002082P07LogP0_exact hBridge19
theorem q11EdgeS004G002082P07LogP2_exact : (q11EdgeS004G002082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G002082P07LogP2 := by
  have hBridge1 : q11EdgeS004G002082P07LogP2 = N3.frac (13283033394239552203036736808640511783400481) (57359314794938978366852196461568404498188530721) := rfl
  have hBridge2 : q11EdgeS004G002082P07LogP1 = N3.frac (3644589605736090583441) (239498047580640995852689) := rfl
  have hBridge3 : q11EdgeS004G002082P07LogY = N3.frac (-60370436521) (489385377367) := rfl
  have hInt4 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60370436521 : Int) * (-60370436521 : Int) * (239498047580640995852689 : Int) = (3644589605736090583441 : Int) * 489385377367 * 489385377367 := rfl
  have hBridge8 : (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) = N3.frac (3644589605736090583441) (239498047580640995852689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P07LogY ^ 2) = (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) := pow_two q11EdgeS004G002082P07LogY
  have hBridge10 : (q11EdgeS004G002082P07LogY ^ 2) = N3.frac (3644589605736090583441) (239498047580640995852689) := hBridge9.trans hBridge8
  have hInt11 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57359314794938978366852196461568404498188530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3644589605736090583441 : Int) * (3644589605736090583441 : Int) * (57359314794938978366852196461568404498188530721 : Int) = (13283033394239552203036736808640511783400481 : Int) * 239498047580640995852689 * 239498047580640995852689 := rfl
  have hBridge15 : (q11EdgeS004G002082P07LogP1 * (q11EdgeS004G002082P07LogY ^ 2)) = N3.frac (13283033394239552203036736808640511783400481) (57359314794938978366852196461568404498188530721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57359314794938978366852196461568404498188530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57359314794938978366852196461568404498188530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13283033394239552203036736808640511783400481 : Int) * 57359314794938978366852196461568404498188530721 = (13283033394239552203036736808640511783400481 : Int) * 57359314794938978366852196461568404498188530721 := rfl
  have hBridge19 : (q11EdgeS004G002082P07LogP1 * (q11EdgeS004G002082P07LogY ^ 2)) = q11EdgeS004G002082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P07LogY ^ 2) 1 q11EdgeS004G002082P07LogP1 q11EdgeS004G002082P07LogP2 q11EdgeS004G002082P07LogP1_exact hBridge19
theorem q11EdgeS004G002082P07LogP3_exact : (q11EdgeS004G002082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G002082P07LogP3 := by
  have hBridge1 : q11EdgeS004G002082P07LogP3 = N3.frac (48411205441290854640074618955543971917090359293272100478250035121) (13737443903951260466997596726600200330255558342487967325585387466958769) := rfl
  have hBridge2 : q11EdgeS004G002082P07LogP2 = N3.frac (13283033394239552203036736808640511783400481) (57359314794938978366852196461568404498188530721) := rfl
  have hBridge3 : q11EdgeS004G002082P07LogY = N3.frac (-60370436521) (489385377367) := rfl
  have hInt4 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60370436521 : Int) * (-60370436521 : Int) * (239498047580640995852689 : Int) = (3644589605736090583441 : Int) * 489385377367 * 489385377367 := rfl
  have hBridge8 : (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) = N3.frac (3644589605736090583441) (239498047580640995852689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P07LogY ^ 2) = (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) := pow_two q11EdgeS004G002082P07LogY
  have hBridge10 : (q11EdgeS004G002082P07LogY ^ 2) = N3.frac (3644589605736090583441) (239498047580640995852689) := hBridge9.trans hBridge8
  have hInt11 : (57359314794938978366852196461568404498188530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13737443903951260466997596726600200330255558342487967325585387466958769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13283033394239552203036736808640511783400481 : Int) * (3644589605736090583441 : Int) * (13737443903951260466997596726600200330255558342487967325585387466958769 : Int) = (48411205441290854640074618955543971917090359293272100478250035121 : Int) * 57359314794938978366852196461568404498188530721 * 239498047580640995852689 := rfl
  have hBridge15 : (q11EdgeS004G002082P07LogP2 * (q11EdgeS004G002082P07LogY ^ 2)) = N3.frac (48411205441290854640074618955543971917090359293272100478250035121) (13737443903951260466997596726600200330255558342487967325585387466958769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13737443903951260466997596726600200330255558342487967325585387466958769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13737443903951260466997596726600200330255558342487967325585387466958769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48411205441290854640074618955543971917090359293272100478250035121 : Int) * 13737443903951260466997596726600200330255558342487967325585387466958769 = (48411205441290854640074618955543971917090359293272100478250035121 : Int) * 13737443903951260466997596726600200330255558342487967325585387466958769 := rfl
  have hBridge19 : (q11EdgeS004G002082P07LogP2 * (q11EdgeS004G002082P07LogY ^ 2)) = q11EdgeS004G002082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P07LogY ^ 2) 2 q11EdgeS004G002082P07LogP2 q11EdgeS004G002082P07LogP3 q11EdgeS004G002082P07LogP2_exact hBridge19
theorem q11EdgeS004G002082P07LogP4_exact : (q11EdgeS004G002082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G002082P07LogP4 := by
  have hBridge1 : q11EdgeS004G002082P07LogP4 = N3.frac (176438976152483119061143871733901565496201565655956205690846583459884160687895631031361) (3290090993744905573894943983792286491190558276087339515145559341028012912185690709948760779841) := rfl
  have hBridge2 : q11EdgeS004G002082P07LogP3 = N3.frac (48411205441290854640074618955543971917090359293272100478250035121) (13737443903951260466997596726600200330255558342487967325585387466958769) := rfl
  have hBridge3 : q11EdgeS004G002082P07LogY = N3.frac (-60370436521) (489385377367) := rfl
  have hInt4 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60370436521 : Int) * (-60370436521 : Int) * (239498047580640995852689 : Int) = (3644589605736090583441 : Int) * 489385377367 * 489385377367 := rfl
  have hBridge8 : (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) = N3.frac (3644589605736090583441) (239498047580640995852689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P07LogY ^ 2) = (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) := pow_two q11EdgeS004G002082P07LogY
  have hBridge10 : (q11EdgeS004G002082P07LogY ^ 2) = N3.frac (3644589605736090583441) (239498047580640995852689) := hBridge9.trans hBridge8
  have hInt11 : (13737443903951260466997596726600200330255558342487967325585387466958769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3290090993744905573894943983792286491190558276087339515145559341028012912185690709948760779841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48411205441290854640074618955543971917090359293272100478250035121 : Int) * (3644589605736090583441 : Int) * (3290090993744905573894943983792286491190558276087339515145559341028012912185690709948760779841 : Int) = (176438976152483119061143871733901565496201565655956205690846583459884160687895631031361 : Int) * 13737443903951260466997596726600200330255558342487967325585387466958769 * 239498047580640995852689 := rfl
  have hBridge15 : (q11EdgeS004G002082P07LogP3 * (q11EdgeS004G002082P07LogY ^ 2)) = N3.frac (176438976152483119061143871733901565496201565655956205690846583459884160687895631031361) (3290090993744905573894943983792286491190558276087339515145559341028012912185690709948760779841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3290090993744905573894943983792286491190558276087339515145559341028012912185690709948760779841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3290090993744905573894943983792286491190558276087339515145559341028012912185690709948760779841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (176438976152483119061143871733901565496201565655956205690846583459884160687895631031361 : Int) * 3290090993744905573894943983792286491190558276087339515145559341028012912185690709948760779841 = (176438976152483119061143871733901565496201565655956205690846583459884160687895631031361 : Int) * 3290090993744905573894943983792286491190558276087339515145559341028012912185690709948760779841 := rfl
  have hBridge19 : (q11EdgeS004G002082P07LogP3 * (q11EdgeS004G002082P07LogY ^ 2)) = q11EdgeS004G002082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P07LogY ^ 2) 3 q11EdgeS004G002082P07LogP3 q11EdgeS004G002082P07LogP4 q11EdgeS004G002082P07LogP3_exact hBridge19
theorem q11EdgeS004G002082P07LogP5_exact : (q11EdgeS004G002082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G002082P07LogP5 := by
  have hBridge1 : q11EdgeS004G002082P07LogP5 = N3.frac (643047658532057939566036298821451832398132164819785278729131773051378612639461698440841420554794383058293201) (787970369364555812201258415265408357421944404128410083222911851754388654195257015524954057507725754526353062396842449) := rfl
  have hBridge2 : q11EdgeS004G002082P07LogP4 = N3.frac (176438976152483119061143871733901565496201565655956205690846583459884160687895631031361) (3290090993744905573894943983792286491190558276087339515145559341028012912185690709948760779841) := rfl
  have hBridge3 : q11EdgeS004G002082P07LogY = N3.frac (-60370436521) (489385377367) := rfl
  have hInt4 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60370436521 : Int) * (-60370436521 : Int) * (239498047580640995852689 : Int) = (3644589605736090583441 : Int) * 489385377367 * 489385377367 := rfl
  have hBridge8 : (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) = N3.frac (3644589605736090583441) (239498047580640995852689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P07LogY ^ 2) = (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) := pow_two q11EdgeS004G002082P07LogY
  have hBridge10 : (q11EdgeS004G002082P07LogY ^ 2) = N3.frac (3644589605736090583441) (239498047580640995852689) := hBridge9.trans hBridge8
  have hInt11 : (3290090993744905573894943983792286491190558276087339515145559341028012912185690709948760779841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (787970369364555812201258415265408357421944404128410083222911851754388654195257015524954057507725754526353062396842449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (176438976152483119061143871733901565496201565655956205690846583459884160687895631031361 : Int) * (3644589605736090583441 : Int) * (787970369364555812201258415265408357421944404128410083222911851754388654195257015524954057507725754526353062396842449 : Int) = (643047658532057939566036298821451832398132164819785278729131773051378612639461698440841420554794383058293201 : Int) * 3290090993744905573894943983792286491190558276087339515145559341028012912185690709948760779841 * 239498047580640995852689 := rfl
  have hBridge15 : (q11EdgeS004G002082P07LogP4 * (q11EdgeS004G002082P07LogY ^ 2)) = N3.frac (643047658532057939566036298821451832398132164819785278729131773051378612639461698440841420554794383058293201) (787970369364555812201258415265408357421944404128410083222911851754388654195257015524954057507725754526353062396842449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (787970369364555812201258415265408357421944404128410083222911851754388654195257015524954057507725754526353062396842449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (787970369364555812201258415265408357421944404128410083222911851754388654195257015524954057507725754526353062396842449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (643047658532057939566036298821451832398132164819785278729131773051378612639461698440841420554794383058293201 : Int) * 787970369364555812201258415265408357421944404128410083222911851754388654195257015524954057507725754526353062396842449 = (643047658532057939566036298821451832398132164819785278729131773051378612639461698440841420554794383058293201 : Int) * 787970369364555812201258415265408357421944404128410083222911851754388654195257015524954057507725754526353062396842449 := rfl
  have hBridge19 : (q11EdgeS004G002082P07LogP4 * (q11EdgeS004G002082P07LogY ^ 2)) = q11EdgeS004G002082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P07LogY ^ 2) 4 q11EdgeS004G002082P07LogP4 q11EdgeS004G002082P07LogP5 q11EdgeS004G002082P07LogP4_exact hBridge19
theorem q11EdgeS004G002082P07LogP6_exact : (q11EdgeS004G002082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G002082P07LogP6 := by
  have hBridge1 : q11EdgeS004G002082P07LogP6 = N3.frac (2343644812278869251949325576074917076913701409314955776589045391178343036373863802780305847392928702685781356741944293237733484641) (188717365014207648014947032211045845701942374320372172676557344650763816211944619630518041470065286212193621114025467274918253867697945995361) := rfl
  have hBridge2 : q11EdgeS004G002082P07LogP5 = N3.frac (643047658532057939566036298821451832398132164819785278729131773051378612639461698440841420554794383058293201) (787970369364555812201258415265408357421944404128410083222911851754388654195257015524954057507725754526353062396842449) := rfl
  have hBridge3 : q11EdgeS004G002082P07LogY = N3.frac (-60370436521) (489385377367) := rfl
  have hInt4 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60370436521 : Int) * (-60370436521 : Int) * (239498047580640995852689 : Int) = (3644589605736090583441 : Int) * 489385377367 * 489385377367 := rfl
  have hBridge8 : (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) = N3.frac (3644589605736090583441) (239498047580640995852689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P07LogY ^ 2) = (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) := pow_two q11EdgeS004G002082P07LogY
  have hBridge10 : (q11EdgeS004G002082P07LogY ^ 2) = N3.frac (3644589605736090583441) (239498047580640995852689) := hBridge9.trans hBridge8
  have hInt11 : (787970369364555812201258415265408357421944404128410083222911851754388654195257015524954057507725754526353062396842449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (188717365014207648014947032211045845701942374320372172676557344650763816211944619630518041470065286212193621114025467274918253867697945995361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (643047658532057939566036298821451832398132164819785278729131773051378612639461698440841420554794383058293201 : Int) * (3644589605736090583441 : Int) * (188717365014207648014947032211045845701942374320372172676557344650763816211944619630518041470065286212193621114025467274918253867697945995361 : Int) = (2343644812278869251949325576074917076913701409314955776589045391178343036373863802780305847392928702685781356741944293237733484641 : Int) * 787970369364555812201258415265408357421944404128410083222911851754388654195257015524954057507725754526353062396842449 * 239498047580640995852689 := rfl
  have hBridge15 : (q11EdgeS004G002082P07LogP5 * (q11EdgeS004G002082P07LogY ^ 2)) = N3.frac (2343644812278869251949325576074917076913701409314955776589045391178343036373863802780305847392928702685781356741944293237733484641) (188717365014207648014947032211045845701942374320372172676557344650763816211944619630518041470065286212193621114025467274918253867697945995361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (188717365014207648014947032211045845701942374320372172676557344650763816211944619630518041470065286212193621114025467274918253867697945995361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (188717365014207648014947032211045845701942374320372172676557344650763816211944619630518041470065286212193621114025467274918253867697945995361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2343644812278869251949325576074917076913701409314955776589045391178343036373863802780305847392928702685781356741944293237733484641 : Int) * 188717365014207648014947032211045845701942374320372172676557344650763816211944619630518041470065286212193621114025467274918253867697945995361 = (2343644812278869251949325576074917076913701409314955776589045391178343036373863802780305847392928702685781356741944293237733484641 : Int) * 188717365014207648014947032211045845701942374320372172676557344650763816211944619630518041470065286212193621114025467274918253867697945995361 := rfl
  have hBridge19 : (q11EdgeS004G002082P07LogP5 * (q11EdgeS004G002082P07LogY ^ 2)) = q11EdgeS004G002082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P07LogY ^ 2) 5 q11EdgeS004G002082P07LogP5 q11EdgeS004G002082P07LogP6 q11EdgeS004G002082P07LogP5_exact hBridge19
def q11EdgeS004G002082P07LogPositive : QI := ⟨((244731893581 : Rat) / 549755813888), ((489463787171 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G002082P07LogPositive_exact : logPos q11EdgeS004G002082P07LogArgument q11EdgeS004G002082P07LogK = q11EdgeS004G002082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G002082P07LogArgument q11EdgeS004G002082P07LogK q11EdgeS004G002082P07LogDown q11EdgeS004G002082P07LogUp q11EdgeS004G002082P07LogY q11EdgeS004G002082P07LogH0 q11EdgeS004G002082P07LogP6 q11EdgeS004G002082P07LogPositive
    q11EdgeS004G002082P07LogDown_exact q11EdgeS004G002082P07LogUp_exact q11EdgeS004G002082P07LogY_exact q11EdgeS004G002082P07LogH0_exact q11EdgeS004G002082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P07LogDown = N3.frac (214507470423) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G002082P07LogUp = N3.frac (858029881693) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G002082P07LogY = N3.frac (-60370436521) (489385377367) := rfl
  have hBridge7 : q11EdgeS004G002082P07LogH0 = N3.frac (2744294817286611583939656577044940318274675197637225020493753622947080081403437762148586805095455693286706580860750523692) (2730317329848185889277360408894639958467037360304940938367389566328956686786565558793965809264269739433813361205059085785) := rfl
  have hBridge8 : q11EdgeS004G002082P07LogP6 = N3.frac (2343644812278869251949325576074917076913701409314955776589045391178343036373863802780305847392928702685781356741944293237733484641) (188717365014207648014947032211045845701942374320372172676557344650763816211944619630518041470065286212193621114025467274918253867697945995361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (214507470423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214507470422 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G002082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (489385377367 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489385377366 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-60370436521 : Int) * 1 < (0 : Int) * 489385377367 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60370436520 rfl
  have hBridge16 : q11EdgeS004G002082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G002082P07LogY) = N3.frac (60370436521) (489385377367) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-60370436521) (489385377367))
  have hInt18 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2730317329848185889277360408894639958467037360304940938367389566328956686786565558793965809264269739433813361205059085785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1336177376799414264244365502636568799417988285403321067317572031804594945022441408576270182969290191062495512693184518566424250428095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-60370436521 : Int) * (2744294817286611583939656577044940318274675197637225020493753622947080081403437762148586805095455693286706580860750523692 : Int) * (1336177376799414264244365502636568799417988285403321067317572031804594945022441408576270182969290191062495512693184518566424250428095 : Int) = (-165674276061910678091412300479031715248634815260851222286311077171140466996669752010965556286873407277133165493006893030965392555532 : Int) * 489385377367 * 2730317329848185889277360408894639958467037360304940938367389566328956686786565558793965809264269739433813361205059085785 := rfl
  have hBridge22 : (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogH0) = N3.frac (-165674276061910678091412300479031715248634815260851222286311077171140466996669752010965556286873407277133165493006893030965392555532) (1336177376799414264244365502636568799417988285403321067317572031804594945022441408576270182969290191062495512693184518566424250428095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1336177376799414264244365502636568799417988285403321067317572031804594945022441408576270182969290191062495512693184518566424250428095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1336177376799414264244365502636568799417988285403321067317572031804594945022441408576270182969290191062495512693184518566424250428095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-165674276061910678091412300479031715248634815260851222286311077171140466996669752010965556286873407277133165493006893030965392555532 : Int) * (1336177376799414264244365502636568799417988285403321067317572031804594945022441408576270182969290191062495512693184518566424250428095 : Int) = (-331348552123821356182824600958063430497269630521702444572622154342280933993339504021931112573746814554266330986013786061930785111064 : Int) * 1 * 1336177376799414264244365502636568799417988285403321067317572031804594945022441408576270182969290191062495512693184518566424250428095 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogH0)) = N3.frac (-331348552123821356182824600958063430497269630521702444572622154342280933993339504021931112573746814554266330986013786061930785111064) (1336177376799414264244365502636568799417988285403321067317572031804594945022441408576270182969290191062495512693184518566424250428095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (188717365014207648014947032211045845701942374320372172676557344650763816211944619630518041470065286212193621114025467274918253867697945995361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92355518893183893140292361815119375584582723861663305881202702546329529021671550130786347834529655527081237305757572238784378803120066592510529416394487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60370436521 : Int) * (2343644812278869251949325576074917076913701409314955776589045391178343036373863802780305847392928702685781356741944293237733484641 : Int) * (92355518893183893140292361815119375584582723861663305881202702546329529021671550130786347834529655527081237305757572238784378803120066592510529416394487 : Int) = (141486860367452437524465515199192537732157485526196775806491222692119771667370738729248117468999915589770845606474803333026798896435618973961 : Int) * 489385377367 * 188717365014207648014947032211045845701942374320372172676557344650763816211944619630518041470065286212193621114025467274918253867697945995361 := rfl
  have hBridge32 : ((-q11EdgeS004G002082P07LogY) * q11EdgeS004G002082P07LogP6) = N3.frac (141486860367452437524465515199192537732157485526196775806491222692119771667370738729248117468999915589770845606474803333026798896435618973961) (92355518893183893140292361815119375584582723861663305881202702546329529021671550130786347834529655527081237305757572238784378803120066592510529416394487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (489385377367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-60370436521 : Int) * (-60370436521 : Int) * (239498047580640995852689 : Int) = (3644589605736090583441 : Int) * 489385377367 * 489385377367 := rfl
  have hBridge37 : (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) = N3.frac (3644589605736090583441) (239498047580640995852689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G002082P07LogY ^ 2) = (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogY) := pow_two q11EdgeS004G002082P07LogY
  have hBridge39 : (q11EdgeS004G002082P07LogY ^ 2) = N3.frac (3644589605736090583441) (239498047580640995852689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 239498047580640995852689 - (3644589605736090583441 : Int) * 1) * (239498047580640995852689 : Int) = (235853457974904905269248 : Int) * 1 * 239498047580640995852689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G002082P07LogY ^ 2)) = N3.frac (235853457974904905269248) (239498047580640995852689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (92355518893183893140292361815119375584582723861663305881202702546329529021671550130786347834529655527081237305757572238784378803120066592510529416394487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (239498047580640995852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (90950087961321595598467633551418212096254084523614636013192266156893859595528137562069210641514224749388783715729994594817310999764805478408589288669184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (235853457974904905269248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (141486860367452437524465515199192537732157485526196775806491222692119771667370738729248117468999915589770845606474803333026798896435618973961 : Int) * 239498047580640995852689 * (90950087961321595598467633551418212096254084523614636013192266156893859595528137562069210641514224749388783715729994594817310999764805478408589288669184 : Int) = (141486860367452437524465515199192537732157485526196775806491222692119771667370738729248117468999915589770845606474803333026798896435618973961 : Int) * 92355518893183893140292361815119375584582723861663305881202702546329529021671550130786347834529655527081237305757572238784378803120066592510529416394487 * (235853457974904905269248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G002082P07LogY) * q11EdgeS004G002082P07LogP6) / ((1 : Rat) - (q11EdgeS004G002082P07LogY ^ 2))) = N3.frac (141486860367452437524465515199192537732157485526196775806491222692119771667370738729248117468999915589770845606474803333026798896435618973961) (90950087961321595598467633551418212096254084523614636013192266156893859595528137562069210641514224749388783715729994594817310999764805478408589288669184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (90950087961321595598467633551418212096254084523614636013192266156893859595528137562069210641514224749388783715729994594817310999764805478408589288669184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (45475043980660797799233816775709106048127042261807318006596133078446929797764068781034605320757112374694391857864997297408655499882402739204294644334592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (141486860367452437524465515199192537732157485526196775806491222692119771667370738729248117468999915589770845606474803333026798896435618973961 : Int) * (45475043980660797799233816775709106048127042261807318006596133078446929797764068781034605320757112374694391857864997297408655499882402739204294644334592 : Int) = (141486860367452437524465515199192537732157485526196775806491222692119771667370738729248117468999915589770845606474803333026798896435618973961 : Int) * 1 * 90950087961321595598467633551418212096254084523614636013192266156893859595528137562069210641514224749388783715729994594817310999764805478408589288669184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G002082P07LogY) * q11EdgeS004G002082P07LogP6) / ((1 : Rat) - (q11EdgeS004G002082P07LogY ^ 2)))) = N3.frac (141486860367452437524465515199192537732157485526196775806491222692119771667370738729248117468999915589770845606474803333026798896435618973961) (45475043980660797799233816775709106048127042261807318006596133078446929797764068781034605320757112374694391857864997297408655499882402739204294644334592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G002082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G002082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G002082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G002082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((858029881693 : Int) * 274877906944 - (214507470423 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G002082P07LogUp - q11EdgeS004G002082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (858029881692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (214507470423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (858029881692 : Int) = (1 : Int) * 1099511627776 * (214507470423 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G002082P07LogUp - q11EdgeS004G002082P07LogDown) / q11EdgeS004G002082P07LogDown) = N3.frac (1) (858029881692) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1336177376799414264244365502636568799417988285403321067317572031804594945022441408576270182969290191062495512693184518566424250428095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (45475043980660797799233816775709106048127042261807318006596133078446929797764068781034605320757112374694391857864997297408655499882402739204294644334592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (52523675797663221458115058375944017485586733812387452297618533705606203916417499442094969145474464792772022595834071878506997102364175163780960314206453760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-331348552123821356182824600958063430497269630521702444572622154342280933993339504021931112573746814554266330986013786061930785111064 : Int) * 45475043980660797799233816775709106048127042261807318006596133078446929797764068781034605320757112374694391857864997297408655499882402739204294644334592 - (141486860367452437524465515199192537732157485526196775806491222692119771667370738729248117468999915589770845606474803333026798896435618973961 : Int) * 1336177376799414264244365502636568799417988285403321067317572031804594945022441408576270182969290191062495512693184518566424250428095) * (52523675797663221458115058375944017485586733812387452297618533705606203916417499442094969145474464792772022595834071878506997102364175163780960314206453760 : Int) = (-13024950302393631944645082333545291811097928592968583481695773659300135082836738044388518775475764518095274935355083188690514944164274184913383706332218267 : Int) * 1336177376799414264244365502636568799417988285403321067317572031804594945022441408576270182969290191062495512693184518566424250428095 * 45475043980660797799233816775709106048127042261807318006596133078446929797764068781034605320757112374694391857864997297408655499882402739204294644334592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P07LogY) * q11EdgeS004G002082P07LogP6) / ((1 : Rat) - (q11EdgeS004G002082P07LogY ^ 2))))) = N3.frac (-13024950302393631944645082333545291811097928592968583481695773659300135082836738044388518775475764518095274935355083188690514944164274184913383706332218267) (52523675797663221458115058375944017485586733812387452297618533705606203916417499442094969145474464792772022595834071878506997102364175163780960314206453760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G002082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (52523675797663221458115058375944017485586733812387452297618533705606203916417499442094969145474464792772022595834071878506997102364175163780960314206453760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5009048061147997041522508466333772419508622533072228650819638605652447120324850029191491045520254592206194171508223712778758726345460430505844146176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-13024950302393631944645082333545291811097928592968583481695773659300135082836738044388518775475764518095274935355083188690514944164274184913383706332218267 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 52523675797663221458115058375944017485586733812387452297618533705606203916417499442094969145474464792772022595834071878506997102364175163780960314206453760) * (5009048061147997041522508466333772419508622533072228650819638605652447120324850029191491045520254592206194171508223712778758726345460430505844146176000000000000000000000 : Int) = (2229851483287932061672552616138545419198245713704619421782564325213822629962207492454946166148582733906336229658583303392328035431789787995363002534028584413159093042517 : Int) * 52523675797663221458115058375944017485586733812387452297618533705606203916417499442094969145474464792772022595834071878506997102364175163780960314206453760 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P07LogY) * q11EdgeS004G002082P07LogP6) / ((1 : Rat) - (q11EdgeS004G002082P07LogY ^ 2))))) + ((q11EdgeS004G002082P07LogK : Rat) * L2.lo)) = N3.frac (2229851483287932061672552616138545419198245713704619421782564325213822629962207492454946166148582733906336229658583303392328035431789787995363002534028584413159093042517) (5009048061147997041522508466333772419508622533072228650819638605652447120324850029191491045520254592206194171508223712778758726345460430505844146176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1336177376799414264244365502636568799417988285403321067317572031804594945022441408576270182969290191062495512693184518566424250428095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (45475043980660797799233816775709106048127042261807318006596133078446929797764068781034605320757112374694391857864997297408655499882402739204294644334592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (52523675797663221458115058375944017485586733812387452297618533705606203916417499442094969145474464792772022595834071878506997102364175163780960314206453760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-331348552123821356182824600958063430497269630521702444572622154342280933993339504021931112573746814554266330986013786061930785111064 : Int) * 45475043980660797799233816775709106048127042261807318006596133078446929797764068781034605320757112374694391857864997297408655499882402739204294644334592 + (141486860367452437524465515199192537732157485526196775806491222692119771667370738729248117468999915589770845606474803333026798896435618973961 : Int) * 1336177376799414264244365502636568799417988285403321067317572031804594945022441408576270182969290191062495512693184518566424250428095) * (52523675797663221458115058375944017485586733812387452297618533705606203916417499442094969145474464792772022595834071878506997102364175163780960314206453760 : Int) = (-13024950302066797297196267202863776470987793830807299690130259107187140358417941371836892369011201366741885130342712535339558148464982279462617426502368357 : Int) * 1336177376799414264244365502636568799417988285403321067317572031804594945022441408576270182969290191062495512693184518566424250428095 * 45475043980660797799233816775709106048127042261807318006596133078446929797764068781034605320757112374694391857864997297408655499882402739204294644334592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P07LogY) * q11EdgeS004G002082P07LogP6) / ((1 : Rat) - (q11EdgeS004G002082P07LogY ^ 2))))) = N3.frac (-13024950302066797297196267202863776470987793830807299690130259107187140358417941371836892369011201366741885130342712535339558148464982279462617426502368357) (52523675797663221458115058375944017485586733812387452297618533705606203916417499442094969145474464792772022595834071878506997102364175163780960314206453760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (52523675797663221458115058375944017485586733812387452297618533705606203916417499442094969145474464792772022595834071878506997102364175163780960314206453760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (858029881692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (52523675797663221458115058375944017485586733812387452297618533705606203916417499442094969145474464792772022595834071878506997102364175163780960314206453760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13024950302066797297196267202863776470987793830807299690130259107187140358417941371836892369011201366741885130342712535339558148464982279462617426502368357 : Int) * 858029881692 + (1 : Int) * 52523675797663221458115058375944017485586733812387452297618533705606203916417499442094969145474464792772022595834071878506997102364175163780960314206453760) * (52523675797663221458115058375944017485586733812387452297618533705606203916417499442094969145474464792772022595834071878506997102364175163780960314206453760 : Int) = (-13024950302005583023756175966416998316469450739957654425917796406878694637642207962221977128094814653595079396551277765001809024312061778563950951573503077 : Int) * 52523675797663221458115058375944017485586733812387452297618533705606203916417499442094969145474464792772022595834071878506997102364175163780960314206453760 * 858029881692 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P07LogY) * q11EdgeS004G002082P07LogP6) / ((1 : Rat) - (q11EdgeS004G002082P07LogY ^ 2))))) + ((q11EdgeS004G002082P07LogUp - q11EdgeS004G002082P07LogDown) / q11EdgeS004G002082P07LogDown)) = N3.frac (-13024950302005583023756175966416998316469450739957654425917796406878694637642207962221977128094814653595079396551277765001809024312061778563950951573503077) (52523675797663221458115058375944017485586733812387452297618533705606203916417499442094969145474464792772022595834071878506997102364175163780960314206453760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G002082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (52523675797663221458115058375944017485586733812387452297618533705606203916417499442094969145474464792772022595834071878506997102364175163780960314206453760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5009048061147997041522508466333772419508622533072228650819638605652447120324850029191491045520254592206194171508223712778758726345460430505844146176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13024950302005583023756175966416998316469450739957654425917796406878694637642207962221977128094814653595079396551277765001809024312061778563950951573503077 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 52523675797663221458115058375944017485586733812387452297618533705606203916417499442094969145474464792772022595834071878506997102364175163780960314206453760) * (5009048061147997041522508466333772419508622533072228650819638605652447120324850029191491045520254592206194171508223712778758726345460430505844146176000000000000000000000 : Int) = (2229851483324939290613652740776717255678061474449369737760000771044532840523211045451786438222077393706130475182921061311780506444672638473338824206571095891943745782443 : Int) * 52523675797663221458115058375944017485586733812387452297618533705606203916417499442094969145474464792772022595834071878506997102364175163780960314206453760 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P07LogY) * q11EdgeS004G002082P07LogP6) / ((1 : Rat) - (q11EdgeS004G002082P07LogY ^ 2))))) + ((q11EdgeS004G002082P07LogUp - q11EdgeS004G002082P07LogDown) / q11EdgeS004G002082P07LogDown)) + ((q11EdgeS004G002082P07LogK : Rat) * L2.hi)) = N3.frac (2229851483324939290613652740776717255678061474449369737760000771044532840523211045451786438222077393706130475182921061311780506444672638473338824206571095891943745782443) (5009048061147997041522508466333772419508622533072228650819638605652447120324850029191491045520254592206194171508223712778758726345460430505844146176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5009048061147997041522508466333772419508622533072228650819638605652447120324850029191491045520254592206194171508223712778758726345460430505844146176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (489463787162 : Int) * 5009048061147997041522508466333772419508622533072228650819638605652447120324850029191491045520254592206194171508223712778758726345460430505844146176000000000000000000000 ≤ (2229851483287932061672552616138545419198245713704619421782564325213822629962207492454946166148582733906336229658583303392328035431789787995363002534028584413159093042517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2670256312109187673562735404657229367518341376949205424449331677949870403647637438524003153098287011125360758770080161262746573830127695163301486513576105633703046152192 rfl
  have hInt115 : (2229851483287932061672552616138545419198245713704619421782564325213822629962207492454946166148582733906336229658583303392328035431789787995363002534028584413159093042517 : Int) * 1099511627776 < ((489463787162 : Int)+1) * 5009048061147997041522508466333772419508622533072228650819638605652447120324850029191491045520254592206194171508223712778758726345460430505844146176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2338791749038809367959773061676543051990281156123023226370306927702576716677212590667487892421967581080833412738143551516012152515332735342542659662423894366296953847807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P07LogY) * q11EdgeS004G002082P07LogP6) / ((1 : Rat) - (q11EdgeS004G002082P07LogY ^ 2))))) + ((q11EdgeS004G002082P07LogK : Rat) * L2.lo))) = N3.frac (489463787162) 1099511627776 := root129_rdn_cert (489463787162 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5009048061147997041522508466333772419508622533072228650819638605652447120324850029191491045520254592206194171508223712778758726345460430505844146176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((489463787171 : Int)-1) * 5009048061147997041522508466333772419508622533072228650819638605652447120324850029191491045520254592206194171508223712778758726345460430505844146176000000000000000000000 < (2229851483324939290613652740776717255678061474449369737760000771044532840523211045451786438222077393706130475182921061311780506444672638473338824206571095891943745782443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3287750355433306210495466626708574876489543079412863260804454976803016144724167737190902890251371439818218221139711957072955158500459575864863957703254529876637691936767 rfl
  have hInt119 : (2229851483324939290613652740776717255678061474449369737760000771044532840523211045451786438222077393706130475182921061311780506444672638473338824206571095891943745782443 : Int) * 1099511627776 ≤ (489463787171 : Int) * 5009048061147997041522508466333772419508622533072228650819638605652447120324850029191491045520254592206194171508223712778758726345460430505844146176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1721297705714690831027041839625197543019079453659365390015183628849430975600682292000588155268883152387975950368511755705803567845000854640980188472745470123362308063232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P07LogY) * q11EdgeS004G002082P07LogP6) / ((1 : Rat) - (q11EdgeS004G002082P07LogY ^ 2))))) + ((q11EdgeS004G002082P07LogUp - q11EdgeS004G002082P07LogDown) / q11EdgeS004G002082P07LogDown)) + ((q11EdgeS004G002082P07LogK : Rat) * L2.hi))) = N3.frac (489463787171) 1099511627776 := root129_rup_cert (489463787171 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G002082P07LogPositive.lo = N3.frac (244731893581) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G002082P07LogPositive.hi = N3.frac (489463787171) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (489463787162 : Int) * 549755813888 = (244731893581 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P07LogY) * q11EdgeS004G002082P07LogP6) / ((1 : Rat) - (q11EdgeS004G002082P07LogY ^ 2))))) + ((q11EdgeS004G002082P07LogK : Rat) * L2.lo))) = q11EdgeS004G002082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (489463787171 : Int) * 1099511627776 = (489463787171 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G002082P07LogY * q11EdgeS004G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P07LogY) * q11EdgeS004G002082P07LogP6) / ((1 : Rat) - (q11EdgeS004G002082P07LogY ^ 2))))) + ((q11EdgeS004G002082P07LogUp - q11EdgeS004G002082P07LogDown) / q11EdgeS004G002082P07LogDown)) + ((q11EdgeS004G002082P07LogK : Rat) * L2.hi))) = q11EdgeS004G002082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G002082P07LogValue : QI := ⟨((244731893581 : Rat) / 549755813888), ((489463787171 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G002082P07LogValue_exact : logI q11EdgeS004G002082P07LogArgument = q11EdgeS004G002082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G002082P07LogArgument q11EdgeS004G002082P07LogK q11EdgeS004G002082P07LogPositive q11EdgeS004G002082P07LogValue q11EdgeS004G002082P07LogK_exact q11EdgeS004G002082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P07LogArgument = N3.frac (1119341072865327271814595415216541983289) (717182787757260914916034842479344140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (717182787757260914916034842479344140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 717182787757260914916034842479344140624 rfl
  have hInt7 : (0 : Int) * 717182787757260914916034842479344140625 < (1119341072865327271814595415216541983289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1119341072865327271814595415216541983288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G002082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082P07LogPositive.lo = N3.frac (244731893581) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G002082P07LogPositive.hi = N3.frac (489463787171) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G002082P07LogValue.lo = N3.frac (244731893581) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G002082P07LogValue.hi = N3.frac (489463787171) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (244731893581 : Int) * 549755813888 = (244731893581 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G002082P07LogPositive.lo = q11EdgeS004G002082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (489463787171 : Int) * 1099511627776 = (489463787171 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G002082P07LogPositive.hi = q11EdgeS004G002082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G002082P07AtanMagnitude : Rat := ((29764801446302468267 : Rat) / 15277358008750000000)
def q11EdgeS004G002082P07AtanReduced : Rat := ((15277358008750000000 : Rat) / 29764801446302468267)
def q11EdgeS004G002082P07AtanRatio : Rat := ((789914571197531733 : Rat) / 74806960901354936534)
def q11EdgeS004G002082P07AtanDown : Rat := ((11610152925 : Rat) / 1099511627776)
def q11EdgeS004G002082P07AtanUp : Rat := ((5805076463 : Rat) / 549755813888)
def q11EdgeS004G002082P07AtanIndex : Nat := 2
theorem q11EdgeS004G002082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G002082P07AtanArgument = q11EdgeS004G002082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G002082P07AtanArgument = N3.frac (29764801446302468267) (15277358008750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15277358008750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15277358008749999999 rfl
  have hInt5 : (0 : Int) * 15277358008750000000 ≤ (29764801446302468267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29764801446302468267 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G002082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G002082P07AtanMagnitude = N3.frac (29764801446302468267) (15277358008750000000) := rfl
  have hInt8 : (15277358008750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15277358008750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29764801446302468267 : Int) * 15277358008750000000 = (29764801446302468267 : Int) * 15277358008750000000 := rfl
  have hBridge11 : q11EdgeS004G002082P07AtanArgument = q11EdgeS004G002082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G002082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G002082P07AtanMagnitude = q11EdgeS004G002082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G002082P07AtanMagnitude = N3.frac (29764801446302468267) (15277358008750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15277358008750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15277358008749999999 rfl
  have hInt5 : (1 : Int) * 15277358008750000000 < (29764801446302468267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14487443437552468266 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G002082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15277358008750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29764801446302468267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29764801446302468267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15277358008750000000 * (29764801446302468267 : Int) = (15277358008750000000 : Int) * 1 * (29764801446302468267 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G002082P07AtanMagnitude) = N3.frac (15277358008750000000) (29764801446302468267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G002082P07AtanReduced = N3.frac (15277358008750000000) (29764801446302468267) := rfl
  have hInt14 : (29764801446302468267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29764801446302468267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15277358008750000000 : Int) * 29764801446302468267 = (15277358008750000000 : Int) * 29764801446302468267 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G002082P07AtanMagnitude) = q11EdgeS004G002082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G002082P07AtanIndex_exact : atIdx q11EdgeS004G002082P07AtanReduced = q11EdgeS004G002082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G002082P07AtanReduced = N3.frac (15277358008750000000) (29764801446302468267) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (29764801446302468267 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29764801446302468266 rfl
  have hInt12 : (1 : Int) * 29764801446302468267 ≤ (15277358008750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92454062623697531733 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G002082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (29764801446302468267 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29764801446302468266 rfl
  have hInt24 : (3 : Int) * 29764801446302468267 ≤ (15277358008750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32924459731092595199 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G002082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (29764801446302468267 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29764801446302468266 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (15277358008750000000 : Int) * 8 < (5 : Int) * 29764801446302468267 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26605143161512341334 rfl
  have hBridge37 : q11EdgeS004G002082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G002082P07AtanIndex]
theorem q11EdgeS004G002082P07AtanRatio_exact : (q11EdgeS004G002082P07AtanReduced - (q11EdgeS004G002082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G002082P07AtanReduced * ((q11EdgeS004G002082P07AtanIndex : Rat) / 4)) = q11EdgeS004G002082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G002082P07AtanReduced = N3.frac (15277358008750000000) (29764801446302468267) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G002082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G002082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G002082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G002082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29764801446302468267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59529602892604936534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15277358008750000000 : Int) * 2 - (1 : Int) * 29764801446302468267) * (59529602892604936534 : Int) = (789914571197531733 : Int) * 29764801446302468267 * 2 := rfl
  have hBridge16 : (q11EdgeS004G002082P07AtanReduced - ((q11EdgeS004G002082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (789914571197531733) (59529602892604936534) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29764801446302468267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29764801446302468267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15277358008750000000 : Int) * (1 : Int) * (29764801446302468267 : Int) = (7638679004375000000 : Int) * 29764801446302468267 * 2 := rfl
  have hBridge22 : (q11EdgeS004G002082P07AtanReduced * ((q11EdgeS004G002082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (7638679004375000000) (29764801446302468267) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29764801446302468267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29764801446302468267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 29764801446302468267 + (7638679004375000000 : Int) * 1) * (29764801446302468267 : Int) = (37403480450677468267 : Int) * 1 * 29764801446302468267 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G002082P07AtanReduced * ((q11EdgeS004G002082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (37403480450677468267) (29764801446302468267) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59529602892604936534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (29764801446302468267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74806960901354936534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37403480450677468267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (789914571197531733 : Int) * 29764801446302468267 * (74806960901354936534 : Int) = (789914571197531733 : Int) * 59529602892604936534 * (37403480450677468267 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082P07AtanReduced - ((q11EdgeS004G002082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082P07AtanReduced * ((q11EdgeS004G002082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (789914571197531733) (74806960901354936534) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G002082P07AtanRatio = N3.frac (789914571197531733) (74806960901354936534) := rfl
  have hInt35 : (74806960901354936534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (74806960901354936534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (789914571197531733 : Int) * 74806960901354936534 = (789914571197531733 : Int) * 74806960901354936534 := rfl
  have hBridge38 : ((q11EdgeS004G002082P07AtanReduced - ((q11EdgeS004G002082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082P07AtanReduced * ((q11EdgeS004G002082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G002082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G002082P07AtanDown_exact : rdn q11EdgeS004G002082P07AtanRatio = q11EdgeS004G002082P07AtanDown := by
  have hBridge1 : q11EdgeS004G002082P07AtanRatio = N3.frac (789914571197531733) (74806960901354936534) := rfl
  have hInt2 : 0 < (74806960901354936534 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11610152925 : Int) * 74806960901354936534 ≤ (789914571197531733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62152508520834753858 rfl
  have hInt4 : (789914571197531733 : Int) * 1099511627776 < ((11610152925 : Int)+1) * 74806960901354936534 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12654452380520182675 rfl
  have hBridge5 : (rdn q11EdgeS004G002082P07AtanRatio) = N3.frac (11610152925) 1099511627776 := root129_rdn_cert (11610152925 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082P07AtanDown = N3.frac (11610152925) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11610152925 : Int) * 1099511627776 = (11610152925 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G002082P07AtanRatio) = q11EdgeS004G002082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G002082P07AtanUp_exact : rup q11EdgeS004G002082P07AtanRatio = q11EdgeS004G002082P07AtanUp := by
  have hBridge1 : q11EdgeS004G002082P07AtanRatio = N3.frac (789914571197531733) (74806960901354936534) := rfl
  have hInt2 : 0 < (74806960901354936534 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11610152926 : Int)-1) * 74806960901354936534 < (789914571197531733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62152508520834753857 rfl
  have hInt4 : (789914571197531733 : Int) * 1099511627776 ≤ (11610152926 : Int) * 74806960901354936534 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12654452380520182676 rfl
  have hBridge5 : (rup q11EdgeS004G002082P07AtanRatio) = N3.frac (11610152926) 1099511627776 := root129_rup_cert (11610152926 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082P07AtanUp = N3.frac (5805076463) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11610152926 : Int) * 549755813888 = (5805076463 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G002082P07AtanRatio) = q11EdgeS004G002082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G002082P07AtanH0 : Rat := ((28403693016447128141854833735204386564765244068687726708654060261308460285186029051047102739297617834449435694914384431511 : Rat) / (11 * 2 ^ 400))
def q11EdgeS004G002082P07AtanH1 : Rat := ((23494285642526988424809380726888583416534391786028946505890794765877567181459138650045039409610211 : Rat) / (33 * 2 ^ 320))
def q11EdgeS004G002082P07AtanH2 : Rat := ((19433769957708123086371168817185609725956654872997175401368333603657889411 : Rat) / (55 * 2 ^ 240))
def q11EdgeS004G002082P07AtanH3 : Rat := ((16075123942096199540869286963186265450505587837111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G002082P07AtanH4 : Rat := ((13296970854902443947267311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G002082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082P07AtanP1 : Rat := ((134795650941886055625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G002082P07AtanP2 : Rat := ((18169867512846787074965404280820594140625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G002082P07AtanP3 : Rat := ((2449219118922010857085649690539390341967337534632267822265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G002082P07AtanP4 : Rat := ((330144085434405088070707863882384141561857789637989505154177968493628082275390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G002082P07AtanP5 : Rat := ((44501986900744276627533135543487264925370833978565920469742701143592412442303635660881900787353515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G002082P07AtanP6 : Rat := ((5998674292493111161205581991623531453381273675159824124055453358699682508999840164231299671091972560010015964508056640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G002082P07AtanH6_exact : hsum (-q11EdgeS004G002082P07AtanDown ^ 2) 6 0 = q11EdgeS004G002082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G002082P07AtanDown = N3.frac (11610152925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11610152925 : Int) * (11610152925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134795650941886055625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P07AtanDown ^ 2) = (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) := pow_two q11EdgeS004G002082P07AtanDown
  have hBridge8 : (q11EdgeS004G002082P07AtanDown ^ 2) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P07AtanDown ^ 2)) = N3.frac (-134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G002082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G002082P07AtanH5_exact : hsum (-q11EdgeS004G002082P07AtanDown ^ 2) 5 1 = q11EdgeS004G002082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G002082P07AtanDown = N3.frac (11610152925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11610152925 : Int) * (11610152925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134795650941886055625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P07AtanDown ^ 2) = (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) := pow_two q11EdgeS004G002082P07AtanDown
  have hBridge8 : (q11EdgeS004G002082P07AtanDown ^ 2) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P07AtanDown ^ 2)) = N3.frac (-134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-134795650941886055625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P07AtanDown ^ 2)) * q11EdgeS004G002082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082P07AtanDown ^ 2)) * q11EdgeS004G002082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082P07AtanDown ^ 2)) * q11EdgeS004G002082P07AtanH6)) = q11EdgeS004G002082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P07AtanDown ^ 2) 5 0 q11EdgeS004G002082P07AtanH6 q11EdgeS004G002082P07AtanH5 q11EdgeS004G002082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d47e3ec5647c82ce : q11EdgeS004G002082P07AtanH4 = N3.frac (13296970854902443947267311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G002082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P07AtanH4_exact : hsum (-q11EdgeS004G002082P07AtanDown ^ 2) 4 2 = q11EdgeS004G002082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G002082P07AtanDown = N3.frac (11610152925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11610152925 : Int) * (11610152925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134795650941886055625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P07AtanDown ^ 2) = (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) := pow_two q11EdgeS004G002082P07AtanDown
  have hBridge8 : (q11EdgeS004G002082P07AtanDown ^ 2) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P07AtanDown ^ 2)) = N3.frac (-134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P07AtanH4 = N3.frac (13296970854902443947267311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d47e3ec5647c82ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-134795650941886055625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-134795650941886055625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P07AtanDown ^ 2)) * q11EdgeS004G002082P07AtanH5) = N3.frac (-134795650941886055625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-134795650941886055625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296970854902443947267311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082P07AtanDown ^ 2)) * q11EdgeS004G002082P07AtanH5)) = N3.frac (13296970854902443947267311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296970854902443947267311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296970854902443947267311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082P07AtanDown ^ 2)) * q11EdgeS004G002082P07AtanH5)) = q11EdgeS004G002082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P07AtanDown ^ 2) 4 1 q11EdgeS004G002082P07AtanH5 q11EdgeS004G002082P07AtanH4 q11EdgeS004G002082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_09fb5c2779ef83f5 : q11EdgeS004G002082P07AtanH3 = N3.frac (16075123942096199540869286963186265450505587837111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G002082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P07AtanH3_exact : hsum (-q11EdgeS004G002082P07AtanDown ^ 2) 3 3 = q11EdgeS004G002082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G002082P07AtanDown = N3.frac (11610152925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11610152925 : Int) * (11610152925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134795650941886055625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P07AtanDown ^ 2) = (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) := pow_two q11EdgeS004G002082P07AtanDown
  have hBridge8 : (q11EdgeS004G002082P07AtanDown ^ 2) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P07AtanDown ^ 2)) = N3.frac (-134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P07AtanH3 = N3.frac (16075123942096199540869286963186265450505587837111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09fb5c2779ef83f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P07AtanH4 = N3.frac (13296970854902443947267311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d47e3ec5647c82ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-134795650941886055625 : Int) * (13296970854902443947267311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-199152649104651338749456670406823672810019375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P07AtanDown ^ 2)) * q11EdgeS004G002082P07AtanH4) = N3.frac (-199152649104651338749456670406823672810019375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-199152649104651338749456670406823672810019375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075123942096199540869286963186265450505587837111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082P07AtanDown ^ 2)) * q11EdgeS004G002082P07AtanH4)) = N3.frac (16075123942096199540869286963186265450505587837111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075123942096199540869286963186265450505587837111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075123942096199540869286963186265450505587837111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082P07AtanDown ^ 2)) * q11EdgeS004G002082P07AtanH4)) = q11EdgeS004G002082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P07AtanDown ^ 2) 3 2 q11EdgeS004G002082P07AtanH4 q11EdgeS004G002082P07AtanH3 q11EdgeS004G002082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f5987ffc20eb7b93 : q11EdgeS004G002082P07AtanH2 = N3.frac (19433769957708123086371168817185609725956654872997175401368333603657889411) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G002082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P07AtanH2_exact : hsum (-q11EdgeS004G002082P07AtanDown ^ 2) 2 4 = q11EdgeS004G002082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G002082P07AtanDown = N3.frac (11610152925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11610152925 : Int) * (11610152925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134795650941886055625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P07AtanDown ^ 2) = (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) := pow_two q11EdgeS004G002082P07AtanDown
  have hBridge8 : (q11EdgeS004G002082P07AtanDown ^ 2) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P07AtanDown ^ 2)) = N3.frac (-134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P07AtanH2 = N3.frac (19433769957708123086371168817185609725956654872997175401368333603657889411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5987ffc20eb7b93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P07AtanH3 = N3.frac (16075123942096199540869286963186265450505587837111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09fb5c2779ef83f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-134795650941886055625 : Int) * (16075123942096199540869286963186265450505587837111 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-309550970820907809020738197298789629133598526926627593866922112185625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P07AtanDown ^ 2)) * q11EdgeS004G002082P07AtanH3) = N3.frac (-309550970820907809020738197298789629133598526926627593866922112185625) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-309550970820907809020738197298789629133598526926627593866922112185625 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19433769957708123086371168817185609725956654872997175401368333603657889411 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082P07AtanDown ^ 2)) * q11EdgeS004G002082P07AtanH3)) = N3.frac (19433769957708123086371168817185609725956654872997175401368333603657889411) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19433769957708123086371168817185609725956654872997175401368333603657889411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19433769957708123086371168817185609725956654872997175401368333603657889411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082P07AtanDown ^ 2)) * q11EdgeS004G002082P07AtanH3)) = q11EdgeS004G002082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P07AtanDown ^ 2) 2 3 q11EdgeS004G002082P07AtanH3 q11EdgeS004G002082P07AtanH2 q11EdgeS004G002082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_62e5d3ea0ab841a9 : q11EdgeS004G002082P07AtanH1 = N3.frac (23494285642526988424809380726888583416534391786028946505890794765877567181459138650045039409610211) (((33 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G002082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P07AtanH1_exact : hsum (-q11EdgeS004G002082P07AtanDown ^ 2) 1 5 = q11EdgeS004G002082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G002082P07AtanDown = N3.frac (11610152925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11610152925 : Int) * (11610152925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134795650941886055625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P07AtanDown ^ 2) = (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) := pow_two q11EdgeS004G002082P07AtanDown
  have hBridge8 : (q11EdgeS004G002082P07AtanDown ^ 2) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P07AtanDown ^ 2)) = N3.frac (-134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P07AtanH1 = N3.frac (23494285642526988424809380726888583416534391786028946505890794765877567181459138650045039409610211) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_62e5d3ea0ab841a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P07AtanH2 = N3.frac (19433769957708123086371168817185609725956654872997175401368333603657889411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5987ffc20eb7b93
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-134795650941886055625 : Int) * (19433769957708123086371168817185609725956654872997175401368333603657889411 : Int) * (((11 * 2 ^ 320 : Nat) : Int) : Int) = (-523917534340827178619346992163281365119319964744654508887640055616600709302466735847848897375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P07AtanDown ^ 2)) * q11EdgeS004G002082P07AtanH2) = N3.frac (-523917534340827178619346992163281365119319964744654508887640055616600709302466735847848897375) (((11 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 320 : Nat) : Int) + (-523917534340827178619346992163281365119319964744654508887640055616600709302466735847848897375 : Int) * 3) * (((33 * 2 ^ 320 : Nat) : Int) : Int) = (23494285642526988424809380726888583416534391786028946505890794765877567181459138650045039409610211 : Int) * 3 * ((11 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082P07AtanDown ^ 2)) * q11EdgeS004G002082P07AtanH2)) = N3.frac (23494285642526988424809380726888583416534391786028946505890794765877567181459138650045039409610211) (((33 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (23494285642526988424809380726888583416534391786028946505890794765877567181459138650045039409610211 : Int) * ((33 * 2 ^ 320 : Nat) : Int) = (23494285642526988424809380726888583416534391786028946505890794765877567181459138650045039409610211 : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082P07AtanDown ^ 2)) * q11EdgeS004G002082P07AtanH2)) = q11EdgeS004G002082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P07AtanDown ^ 2) 1 4 q11EdgeS004G002082P07AtanH2 q11EdgeS004G002082P07AtanH1 q11EdgeS004G002082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9c2e03c59e9264bd : q11EdgeS004G002082P07AtanH0 = N3.frac (28403693016447128141854833735204386564765244068687726708654060261308460285186029051047102739297617834449435694914384431511) (((11 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G002082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P07AtanH0_exact : hsum (-q11EdgeS004G002082P07AtanDown ^ 2) 0 6 = q11EdgeS004G002082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G002082P07AtanDown = N3.frac (11610152925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11610152925 : Int) * (11610152925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134795650941886055625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P07AtanDown ^ 2) = (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) := pow_two q11EdgeS004G002082P07AtanDown
  have hBridge8 : (q11EdgeS004G002082P07AtanDown ^ 2) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P07AtanDown ^ 2)) = N3.frac (-134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P07AtanH0 = N3.frac (28403693016447128141854833735204386564765244068687726708654060261308460285186029051047102739297617834449435694914384431511) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c2e03c59e9264bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P07AtanH1 = N3.frac (23494285642526988424809380726888583416534391786028946505890794765877567181459138650045039409610211) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_62e5d3ea0ab841a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-134795650941886055625 : Int) * (23494285642526988424809380726888583416534391786028946505890794765877567181459138650045039409610211 : Int) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (-1055642508866344360277156828744052861519652433731932483192660638663556999224089878996146783898311345499196785837995625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P07AtanDown ^ 2)) * q11EdgeS004G002082P07AtanH1) = N3.frac (-1055642508866344360277156828744052861519652433731932483192660638663556999224089878996146783898311345499196785837995625) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 400 : Nat) : Int) + (-1055642508866344360277156828744052861519652433731932483192660638663556999224089878996146783898311345499196785837995625 : Int) * 1) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (28403693016447128141854833735204386564765244068687726708654060261308460285186029051047102739297617834449435694914384431511 : Int) * 1 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082P07AtanDown ^ 2)) * q11EdgeS004G002082P07AtanH1)) = N3.frac (28403693016447128141854833735204386564765244068687726708654060261308460285186029051047102739297617834449435694914384431511) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (28403693016447128141854833735204386564765244068687726708654060261308460285186029051047102739297617834449435694914384431511 : Int) * ((11 * 2 ^ 400 : Nat) : Int) = (28403693016447128141854833735204386564765244068687726708654060261308460285186029051047102739297617834449435694914384431511 : Int) * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082P07AtanDown ^ 2)) * q11EdgeS004G002082P07AtanH1)) = q11EdgeS004G002082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P07AtanDown ^ 2) 0 5 q11EdgeS004G002082P07AtanH1 q11EdgeS004G002082P07AtanH0 q11EdgeS004G002082P07AtanH1_exact hBridge33
theorem q11EdgeS004G002082P07AtanP0_exact : (q11EdgeS004G002082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G002082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G002082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_133da289770a9fbb : q11EdgeS004G002082P07AtanP1 = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G002082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P07AtanP1_exact : (q11EdgeS004G002082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G002082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G002082P07AtanP1 = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_133da289770a9fbb
  have hBridge2 : q11EdgeS004G002082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082P07AtanDown = N3.frac (11610152925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11610152925 : Int) * (11610152925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134795650941886055625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P07AtanDown ^ 2) = (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) := pow_two q11EdgeS004G002082P07AtanDown
  have hBridge10 : (q11EdgeS004G002082P07AtanDown ^ 2) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (134795650941886055625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134795650941886055625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P07AtanP0 * (q11EdgeS004G002082P07AtanDown ^ 2)) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134795650941886055625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (134795650941886055625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P07AtanP0 * (q11EdgeS004G002082P07AtanDown ^ 2)) = q11EdgeS004G002082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P07AtanDown ^ 2) 0 q11EdgeS004G002082P07AtanP0 q11EdgeS004G002082P07AtanP1 q11EdgeS004G002082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5d3c297ee8dbcabe : q11EdgeS004G002082P07AtanP2 = N3.frac (18169867512846787074965404280820594140625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G002082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P07AtanP2_exact : (q11EdgeS004G002082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G002082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G002082P07AtanP2 = N3.frac (18169867512846787074965404280820594140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5d3c297ee8dbcabe
  have hBridge2 : q11EdgeS004G002082P07AtanP1 = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_133da289770a9fbb
  have hBridge3 : q11EdgeS004G002082P07AtanDown = N3.frac (11610152925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11610152925 : Int) * (11610152925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134795650941886055625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P07AtanDown ^ 2) = (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) := pow_two q11EdgeS004G002082P07AtanDown
  have hBridge10 : (q11EdgeS004G002082P07AtanDown ^ 2) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (134795650941886055625 : Int) * (134795650941886055625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (18169867512846787074965404280820594140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P07AtanP1 * (q11EdgeS004G002082P07AtanDown ^ 2)) = N3.frac (18169867512846787074965404280820594140625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18169867512846787074965404280820594140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (18169867512846787074965404280820594140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P07AtanP1 * (q11EdgeS004G002082P07AtanDown ^ 2)) = q11EdgeS004G002082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P07AtanDown ^ 2) 1 q11EdgeS004G002082P07AtanP1 q11EdgeS004G002082P07AtanP2 q11EdgeS004G002082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0807527fbc234fdc : q11EdgeS004G002082P07AtanP3 = N3.frac (2449219118922010857085649690539390341967337534632267822265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G002082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P07AtanP3_exact : (q11EdgeS004G002082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G002082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G002082P07AtanP3 = N3.frac (2449219118922010857085649690539390341967337534632267822265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0807527fbc234fdc
  have hBridge2 : q11EdgeS004G002082P07AtanP2 = N3.frac (18169867512846787074965404280820594140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5d3c297ee8dbcabe
  have hBridge3 : q11EdgeS004G002082P07AtanDown = N3.frac (11610152925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11610152925 : Int) * (11610152925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134795650941886055625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P07AtanDown ^ 2) = (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) := pow_two q11EdgeS004G002082P07AtanDown
  have hBridge10 : (q11EdgeS004G002082P07AtanDown ^ 2) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18169867512846787074965404280820594140625 : Int) * (134795650941886055625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2449219118922010857085649690539390341967337534632267822265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P07AtanP2 * (q11EdgeS004G002082P07AtanDown ^ 2)) = N3.frac (2449219118922010857085649690539390341967337534632267822265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2449219118922010857085649690539390341967337534632267822265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2449219118922010857085649690539390341967337534632267822265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P07AtanP2 * (q11EdgeS004G002082P07AtanDown ^ 2)) = q11EdgeS004G002082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P07AtanDown ^ 2) 2 q11EdgeS004G002082P07AtanP2 q11EdgeS004G002082P07AtanP3 q11EdgeS004G002082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ffdbfbbece994871 : q11EdgeS004G002082P07AtanP4 = N3.frac (330144085434405088070707863882384141561857789637989505154177968493628082275390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G002082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P07AtanP4_exact : (q11EdgeS004G002082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G002082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G002082P07AtanP4 = N3.frac (330144085434405088070707863882384141561857789637989505154177968493628082275390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ffdbfbbece994871
  have hBridge2 : q11EdgeS004G002082P07AtanP3 = N3.frac (2449219118922010857085649690539390341967337534632267822265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0807527fbc234fdc
  have hBridge3 : q11EdgeS004G002082P07AtanDown = N3.frac (11610152925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11610152925 : Int) * (11610152925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134795650941886055625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P07AtanDown ^ 2) = (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) := pow_two q11EdgeS004G002082P07AtanDown
  have hBridge10 : (q11EdgeS004G002082P07AtanDown ^ 2) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2449219118922010857085649690539390341967337534632267822265625 : Int) * (134795650941886055625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (330144085434405088070707863882384141561857789637989505154177968493628082275390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P07AtanP3 * (q11EdgeS004G002082P07AtanDown ^ 2)) = N3.frac (330144085434405088070707863882384141561857789637989505154177968493628082275390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (330144085434405088070707863882384141561857789637989505154177968493628082275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (330144085434405088070707863882384141561857789637989505154177968493628082275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P07AtanP3 * (q11EdgeS004G002082P07AtanDown ^ 2)) = q11EdgeS004G002082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P07AtanDown ^ 2) 3 q11EdgeS004G002082P07AtanP3 q11EdgeS004G002082P07AtanP4 q11EdgeS004G002082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4fb267f355f2eda0 : q11EdgeS004G002082P07AtanP5 = N3.frac (44501986900744276627533135543487264925370833978565920469742701143592412442303635660881900787353515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G002082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P07AtanP5_exact : (q11EdgeS004G002082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G002082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G002082P07AtanP5 = N3.frac (44501986900744276627533135543487264925370833978565920469742701143592412442303635660881900787353515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4fb267f355f2eda0
  have hBridge2 : q11EdgeS004G002082P07AtanP4 = N3.frac (330144085434405088070707863882384141561857789637989505154177968493628082275390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ffdbfbbece994871
  have hBridge3 : q11EdgeS004G002082P07AtanDown = N3.frac (11610152925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11610152925 : Int) * (11610152925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134795650941886055625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P07AtanDown ^ 2) = (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) := pow_two q11EdgeS004G002082P07AtanDown
  have hBridge10 : (q11EdgeS004G002082P07AtanDown ^ 2) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (330144085434405088070707863882384141561857789637989505154177968493628082275390625 : Int) * (134795650941886055625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (44501986900744276627533135543487264925370833978565920469742701143592412442303635660881900787353515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P07AtanP4 * (q11EdgeS004G002082P07AtanDown ^ 2)) = N3.frac (44501986900744276627533135543487264925370833978565920469742701143592412442303635660881900787353515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44501986900744276627533135543487264925370833978565920469742701143592412442303635660881900787353515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (44501986900744276627533135543487264925370833978565920469742701143592412442303635660881900787353515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P07AtanP4 * (q11EdgeS004G002082P07AtanDown ^ 2)) = q11EdgeS004G002082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P07AtanDown ^ 2) 4 q11EdgeS004G002082P07AtanP4 q11EdgeS004G002082P07AtanP5 q11EdgeS004G002082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_95447e998d0f3817 : q11EdgeS004G002082P07AtanP6 = N3.frac (5998674292493111161205581991623531453381273675159824124055453358699682508999840164231299671091972560010015964508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G002082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P07AtanP6_exact : (q11EdgeS004G002082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G002082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G002082P07AtanP6 = N3.frac (5998674292493111161205581991623531453381273675159824124055453358699682508999840164231299671091972560010015964508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_95447e998d0f3817
  have hBridge2 : q11EdgeS004G002082P07AtanP5 = N3.frac (44501986900744276627533135543487264925370833978565920469742701143592412442303635660881900787353515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4fb267f355f2eda0
  have hBridge3 : q11EdgeS004G002082P07AtanDown = N3.frac (11610152925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11610152925 : Int) * (11610152925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134795650941886055625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P07AtanDown ^ 2) = (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanDown) := pow_two q11EdgeS004G002082P07AtanDown
  have hBridge10 : (q11EdgeS004G002082P07AtanDown ^ 2) = N3.frac (134795650941886055625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44501986900744276627533135543487264925370833978565920469742701143592412442303635660881900787353515625 : Int) * (134795650941886055625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5998674292493111161205581991623531453381273675159824124055453358699682508999840164231299671091972560010015964508056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P07AtanP5 * (q11EdgeS004G002082P07AtanDown ^ 2)) = N3.frac (5998674292493111161205581991623531453381273675159824124055453358699682508999840164231299671091972560010015964508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5998674292493111161205581991623531453381273675159824124055453358699682508999840164231299671091972560010015964508056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5998674292493111161205581991623531453381273675159824124055453358699682508999840164231299671091972560010015964508056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P07AtanP5 * (q11EdgeS004G002082P07AtanDown ^ 2)) = q11EdgeS004G002082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P07AtanDown ^ 2) 5 q11EdgeS004G002082P07AtanP5 q11EdgeS004G002082P07AtanP6 q11EdgeS004G002082P07AtanP5_exact hBridge19
def q11EdgeS004G002082P07AtanSeries : QI := ⟨((5182696244527065413226209491410251038394906495989931803418585670028120235458524795083254759901142158556179408965117388011235016578756514573409618933133207025 : Rat) / (143 * 2 ^ 520)), ((5182696244973475455921397912699388870701731271376935638075598995291085078096254674270144087158593656882587121056066202521665719293352926953567672528319420943 : Rat) / (143 * 2 ^ 520))⟩
def q11EdgeS004G002082P07AtanShifted : QI := ⟨((110986832749457306459805640248829703169363751216163644235456445342452524918506347016439072858364772501877618165852183277422669068037809361883042168926761920893111094060539301 : Rat) / (68187713623046875 * 2 ^ 520)), ((22197366549934034271238359404859751328274303462314733723198674508289166328173146884416378992837503746787149564566753452282410876307746436369090836180330521571677089705854687 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS004G002082P07AtanPositive : QI := ⟨((51330801635654844871532969572490719963565165788262810905016507481147713526381461536563322428431979908726110200505796053781808855310450691907429074862891523328275036427942177 : Rat) / (13637542724609375 * 2 ^ 520)), ((256654008178487089255221241780245524008363310353339945602536914136192270016506971752553802080197316929059449717517074989079871579628779004885352555504502331623214485221646939 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G002082P07AtanValue : QI := ⟨((1205713167449 : Rat) / 1099511627776), ((1205713167451 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4107de2fbb394a43 : q11EdgeS004G002082P07AtanSeries.lo = N3.frac (5182696244527065413226209491410251038394906495989931803418585670028120235458524795083254759901142158556179408965117388011235016578756514573409618933133207025) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76e0c89fcd57fe48 : q11EdgeS004G002082P07AtanSeries.hi = N3.frac (5182696244973475455921397912699388870701731271376935638075598995291085078096254674270144087158593656882587121056066202521665719293352926953567672528319420943) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P07AtanSeries_exact : atser q11EdgeS004G002082P07AtanRatio = q11EdgeS004G002082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G002082P07AtanRatio q11EdgeS004G002082P07AtanDown q11EdgeS004G002082P07AtanUp q11EdgeS004G002082P07AtanH0 q11EdgeS004G002082P07AtanP6 q11EdgeS004G002082P07AtanSeries
    q11EdgeS004G002082P07AtanDown_exact q11EdgeS004G002082P07AtanUp_exact q11EdgeS004G002082P07AtanH0_exact q11EdgeS004G002082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P07AtanDown = N3.frac (11610152925) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G002082P07AtanUp = N3.frac (5805076463) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G002082P07AtanH0 = N3.frac (28403693016447128141854833735204386564765244068687726708654060261308460285186029051047102739297617834449435694914384431511) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c2e03c59e9264bd
  have hBridge7 : q11EdgeS004G002082P07AtanP6 = N3.frac (5998674292493111161205581991623531453381273675159824124055453358699682508999840164231299671091972560010015964508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_95447e998d0f3817
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (11610152925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11610152925 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G002082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (11610152925 : Int) * (28403693016447128141854833735204386564765244068687726708654060261308460285186029051047102739297617834449435694914384431511 : Int) * (((11 * 2 ^ 440 : Nat) : Int) : Int) = (329771219555705697904005712816171884147739900362413711158080560555956684507298909356149494181431750146165281597909648032081898819675 : Int) * 1099511627776 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanH0) = N3.frac (329771219555705697904005712816171884147739900362413711158080560555956684507298909356149494181431750146165281597909648032081898819675) (((11 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11610152925 : Int) * (5998674292493111161205581991623531453381273675159824124055453358699682508999840164231299671091972560010015964508056640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (69645525883111200090621134286375269202304095699882331896387984674708193078435833107282504252880003161620024879629909992218017578125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanP6) = N3.frac (69645525883111200090621134286375269202304095699882331896387984674708193078435833107282504252880003161620024879629909992218017578125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (69645525883111200090621134286375269202304095699882331896387984674708193078435833107282504252880003161620024879629909992218017578125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (69645525883111200090621134286375269202304095699882331896387984674708193078435833107282504252880003161620024879629909992218017578125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanP6) / (13 : Rat)) = N3.frac (69645525883111200090621134286375269202304095699882331896387984674708193078435833107282504252880003161620024879629909992218017578125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((329771219555705697904005712816171884147739900362413711158080560555956684507298909356149494181431750146165281597909648032081898819675 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (69645525883111200090621134286375269202304095699882331896387984674708193078435833107282504252880003161620024879629909992218017578125 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (5182696244527065413226209491410251038394906495989931803418585670028120235458524795083254759901142158556179408965117388011235016578756514573409618933133207025 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanH0) - ((q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanP6) / (13 : Rat))) = N3.frac (5182696244527065413226209491410251038394906495989931803418585670028120235458524795083254759901142158556179408965117388011235016578756514573409618933133207025) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((329771219555705697904005712816171884147739900362413711158080560555956684507298909356149494181431750146165281597909648032081898819675 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (69645525883111200090621134286375269202304095699882331896387984674708193078435833107282504252880003161620024879629909992218017578125 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (5182696244527065413226211023611820466841308489654886103674508120718225632869826515618917603481389884144507769180210951371304572219303866431429447729519925775 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanH0) + ((q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanP6) / (13 : Rat))) = N3.frac (5182696244527065413226211023611820466841308489654886103674508120718225632869826515618917603481389884144507769180210951371304572219303866431429447729519925775) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5805076463 : Int) * 1099511627776 - (11610152925 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G002082P07AtanUp - q11EdgeS004G002082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((5182696244527065413226211023611820466841308489654886103674508120718225632869826515618917603481389884144507769180210951371304572219303866431429447729519925775 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 520 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (5182696244973475455921397912699388870701731271376935638075598995291085078096254674270144087158593656882587121056066202521665719293352926953567672528319420943 : Int) * ((143 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanH0) + ((q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G002082P07AtanUp - q11EdgeS004G002082P07AtanDown)) = N3.frac (5182696244973475455921397912699388870701731271376935638075598995291085078096254674270144087158593656882587121056066202521665719293352926953567672528319420943) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G002082P07AtanSeries.lo = N3.frac (5182696244527065413226209491410251038394906495989931803418585670028120235458524795083254759901142158556179408965117388011235016578756514573409618933133207025) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4107de2fbb394a43
  have hBridge52 : q11EdgeS004G002082P07AtanSeries.hi = N3.frac (5182696244973475455921397912699388870701731271376935638075598995291085078096254674270144087158593656882587121056066202521665719293352926953567672528319420943) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76e0c89fcd57fe48
  have hInt53 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (5182696244527065413226209491410251038394906495989931803418585670028120235458524795083254759901142158556179408965117388011235016578756514573409618933133207025 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (5182696244527065413226209491410251038394906495989931803418585670028120235458524795083254759901142158556179408965117388011235016578756514573409618933133207025 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanH0) - ((q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanP6) / (13 : Rat))) = q11EdgeS004G002082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (5182696244973475455921397912699388870701731271376935638075598995291085078096254674270144087158593656882587121056066202521665719293352926953567672528319420943 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (5182696244973475455921397912699388870701731271376935638075598995291085078096254674270144087158593656882587121056066202521665719293352926953567672528319420943 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanH0) + ((q11EdgeS004G002082P07AtanDown * q11EdgeS004G002082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G002082P07AtanUp - q11EdgeS004G002082P07AtanDown)) = q11EdgeS004G002082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b81265dd9cf23936 : q11EdgeS004G002082P07AtanShifted.lo = N3.frac (110986832749457306459805640248829703169363751216163644235456445342452524918506347016439072858364772501877618165852183277422669068037809361883042168926761920893111094060539301) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d89c2764502d1a9 : q11EdgeS004G002082P07AtanShifted.hi = N3.frac (22197366549934034271238359404859751328274303462314733723198674508289166328173146884416378992837503746787149564566753452282410876307746436369090836180330521571677089705854687) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P07AtanShifted_exact : atanS q11EdgeS004G002082P07AtanReduced = q11EdgeS004G002082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G002082P07AtanReduced q11EdgeS004G002082P07AtanRatio q11EdgeS004G002082P07AtanIndex q11EdgeS004G002082P07AtanSeries q11EdgeS004G002082P07AtanShifted
    q11EdgeS004G002082P07AtanIndex_exact q11EdgeS004G002082P07AtanRatio_exact q11EdgeS004G002082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G002082P07AtanSeries.lo = N3.frac (5182696244527065413226209491410251038394906495989931803418585670028120235458524795083254759901142158556179408965117388011235016578756514573409618933133207025) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4107de2fbb394a43
  have hBridge9 : q11EdgeS004G002082P07AtanSeries.hi = N3.frac (5182696244973475455921397912699388870701731271376935638075598995291085078096254674270144087158593656882587121056066202521665719293352926953567672528319420943) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76e0c89fcd57fe48
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((463647609000806116214 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (5182696244527065413226209491410251038394906495989931803418585670028120235458524795083254759901142158556179408965117388011235016578756514573409618933133207025 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (110986832749457306459805640248829703169363751216163644235456445342452524918506347016439072858364772501877618165852183277422669068037809361883042168926761920893111094060539301 : Int) * 1000000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G002082P07AtanSeries.lo) = N3.frac (110986832749457306459805640248829703169363751216163644235456445342452524918506347016439072858364772501877618165852183277422669068037809361883042168926761920893111094060539301) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt17 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : ((463647609000806116215 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (5182696244973475455921397912699388870701731271376935638075598995291085078096254674270144087158593656882587121056066202521665719293352926953567672528319420943 : Int) * 1000000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (22197366549934034271238359404859751328274303462314733723198674508289166328173146884416378992837503746787149564566753452282410876307746436369090836180330521571677089705854687 : Int) * 1000000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G002082P07AtanSeries.hi) = N3.frac (22197366549934034271238359404859751328274303462314733723198674508289166328173146884416378992837503746787149564566753452282410876307746436369090836180330521571677089705854687) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G002082P07AtanShifted.lo = N3.frac (110986832749457306459805640248829703169363751216163644235456445342452524918506347016439072858364772501877618165852183277422669068037809361883042168926761920893111094060539301) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b81265dd9cf23936
  have hBridge21 : q11EdgeS004G002082P07AtanShifted.hi = N3.frac (22197366549934034271238359404859751328274303462314733723198674508289166328173146884416378992837503746787149564566753452282410876307746436369090836180330521571677089705854687) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d89c2764502d1a9
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (110986832749457306459805640248829703169363751216163644235456445342452524918506347016439072858364772501877618165852183277422669068037809361883042168926761920893111094060539301 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (110986832749457306459805640248829703169363751216163644235456445342452524918506347016439072858364772501877618165852183277422669068037809361883042168926761920893111094060539301 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G002082P07AtanSeries.lo) = q11EdgeS004G002082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt27 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt28 : (22197366549934034271238359404859751328274303462314733723198674508289166328173146884416378992837503746787149564566753452282410876307746436369090836180330521571677089705854687 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (22197366549934034271238359404859751328274303462314733723198674508289166328173146884416378992837503746787149564566753452282410876307746436369090836180330521571677089705854687 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G002082P07AtanSeries.hi) = q11EdgeS004G002082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G002082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_acf925e0d2490260 : q11EdgeS004G002082P07AtanPositive.lo = N3.frac (51330801635654844871532969572490719963565165788262810905016507481147713526381461536563322428431979908726110200505796053781808855310450691907429074862891523328275036427942177) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e0c615f644fe11d : q11EdgeS004G002082P07AtanPositive.hi = N3.frac (256654008178487089255221241780245524008363310353339945602536914136192270016506971752553802080197316929059449717517074989079871579628779004885352555504502331623214485221646939) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P07AtanPositive_exact : atanP q11EdgeS004G002082P07AtanMagnitude = q11EdgeS004G002082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G002082P07AtanMagnitude q11EdgeS004G002082P07AtanReduced q11EdgeS004G002082P07AtanShifted q11EdgeS004G002082P07AtanPositive
    q11EdgeS004G002082P07AtanReduced_exact q11EdgeS004G002082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P07AtanMagnitude = N3.frac (29764801446302468267) (15277358008750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15277358008750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15277358008749999999 rfl
  have hInt7 : (1 : Int) * 15277358008750000000 < (29764801446302468267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14487443437552468266 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G002082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G002082P07AtanShifted.lo = N3.frac (110986832749457306459805640248829703169363751216163644235456445342452524918506347016439072858364772501877618165852183277422669068037809361883042168926761920893111094060539301) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b81265dd9cf23936
  have hBridge24 : q11EdgeS004G002082P07AtanShifted.hi = N3.frac (22197366549934034271238359404859751328274303462314733723198674508289166328173146884416378992837503746787149564566753452282410876307746436369090836180330521571677089705854687) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d89c2764502d1a9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) - (22197366549934034271238359404859751328274303462314733723198674508289166328173146884416378992837503746787149564566753452282410876307746436369090836180330521571677089705854687 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (51330801635654844871532969572490719963565165788262810905016507481147713526381461536563322428431979908726110200505796053781808855310450691907429074862891523328275036427942177 : Int) * 100000000000000000000 * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082P07AtanShifted.hi) = N3.frac (51330801635654844871532969572490719963565165788262810905016507481147713526381461536563322428431979908726110200505796053781808855310450691907429074862891523328275036427942177) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (110986832749457306459805640248829703169363751216163644235456445342452524918506347016439072858364772501877618165852183277422669068037809361883042168926761920893111094060539301 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (256654008178487089255221241780245524008363310353339945602536914136192270016506971752553802080197316929059449717517074989079871579628779004885352555504502331623214485221646939 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082P07AtanShifted.lo) = N3.frac (256654008178487089255221241780245524008363310353339945602536914136192270016506971752553802080197316929059449717517074989079871579628779004885352555504502331623214485221646939) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G002082P07AtanPositive.lo = N3.frac (51330801635654844871532969572490719963565165788262810905016507481147713526381461536563322428431979908726110200505796053781808855310450691907429074862891523328275036427942177) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acf925e0d2490260
  have hBridge46 : q11EdgeS004G002082P07AtanPositive.hi = N3.frac (256654008178487089255221241780245524008363310353339945602536914136192270016506971752553802080197316929059449717517074989079871579628779004885352555504502331623214485221646939) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e0c615f644fe11d
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (51330801635654844871532969572490719963565165788262810905016507481147713526381461536563322428431979908726110200505796053781808855310450691907429074862891523328275036427942177 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (51330801635654844871532969572490719963565165788262810905016507481147713526381461536563322428431979908726110200505796053781808855310450691907429074862891523328275036427942177 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082P07AtanShifted.hi) = q11EdgeS004G002082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (256654008178487089255221241780245524008363310353339945602536914136192270016506971752553802080197316929059449717517074989079871579628779004885352555504502331623214485221646939 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (256654008178487089255221241780245524008363310353339945602536914136192270016506971752553802080197316929059449717517074989079871579628779004885352555504502331623214485221646939 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082P07AtanShifted.lo) = q11EdgeS004G002082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G002082P07AtanValue_exact : atanI q11EdgeS004G002082P07AtanArgument = q11EdgeS004G002082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G002082P07AtanArgument q11EdgeS004G002082P07AtanMagnitude q11EdgeS004G002082P07AtanPositive q11EdgeS004G002082P07AtanValue
    q11EdgeS004G002082P07AtanMagnitude_exact q11EdgeS004G002082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P07AtanArgument = N3.frac (29764801446302468267) (15277358008750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15277358008750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15277358008749999999 rfl
  have hInt7 : (0 : Int) * 15277358008750000000 ≤ (29764801446302468267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29764801446302468267 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G002082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082P07AtanPositive.lo = N3.frac (51330801635654844871532969572490719963565165788262810905016507481147713526381461536563322428431979908726110200505796053781808855310450691907429074862891523328275036427942177) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acf925e0d2490260
  have hBridge10 : q11EdgeS004G002082P07AtanPositive.hi = N3.frac (256654008178487089255221241780245524008363310353339945602536914136192270016506971752553802080197316929059449717517074989079871579628779004885352555504502331623214485221646939) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e0c615f644fe11d
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1205713167449 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (51330801635654844871532969572490719963565165788262810905016507481147713526381461536563322428431979908726110200505796053781808855310450691907429074862891523328275036427942177 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2835065480077354093688947766060485875564228719826106055218211258336418832671423459492557307924196172949506488953335803032962472786363087623346792451879309112399563275108352 rfl
  have hInt13 : (51330801635654844871532969572490719963565165788262810905016507481147713526381461536563322428431979908726110200505796053781808855310450691907429074862891523328275036427942177 : Int) * 1099511627776 < ((1205713167449 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 43974420212837474647499664898574182001133752538589720434392855305438294455915422675338205012336233274308173094070773212398844295819798033039251152076197490887600436724891647 rfl
  have hBridge14 : (rdn q11EdgeS004G002082P07AtanPositive.lo) = N3.frac (1205713167449) 1099511627776 := root129_rdn_cert (1205713167449 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1205713167451 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (256654008178487089255221241780245524008363310353339945602536914136192270016506971752553802080197316929059449717517074989079871579628779004885352555504502331623214485221646939 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14175328944414788070566169912186453670261677735787651104722823369837963139941375918918343186369243656053848765543682732260473581154392348362377615527118955634922051457777663 rfl
  have hInt17 : (256654008178487089255221241780245524008363310353339945602536914136192270016506971752553802080197316929059449717517074989079871579628779004885352555504502331623214485221646939 : Int) * 1099511627776 ≤ (1205713167451 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 219872099520159355635376893410986885713228228556291481343332509449035603302992854755235468414932903580234549149576862344898560261876413254950612107113265044365077948542222336 rfl
  have hBridge18 : (rup q11EdgeS004G002082P07AtanPositive.hi) = N3.frac (1205713167451) 1099511627776 := root129_rup_cert (1205713167451 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G002082P07AtanValue.lo = N3.frac (1205713167449) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G002082P07AtanValue.hi = N3.frac (1205713167451) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1205713167449 : Int) * 1099511627776 = (1205713167449 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G002082P07AtanPositive.lo) = q11EdgeS004G002082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1205713167451 : Int) * 1099511627776 = (1205713167451 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G002082P07AtanPositive.hi) = q11EdgeS004G002082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G002082P07 : EV := ⟨⟨((-262216837753 : Rat) / 1099511627776), ((-131108418873 : Rat) / 549755813888)⟩, ⟨((244731893581 : Rat) / 1099511627776), ((489463787171 : Rat) / 2199023255552)⟩, ⟨((1205713167449 : Rat) / 1099511627776), ((1205713167451 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G002082P07AtU_exact : edge q11EdgeS004G002082P07U q11EdgeS004G002082Y = q11EdgeS004G002082P07 := by
  refine q11Edge082_exact q11EdgeS004G002082P07U q11EdgeS004G002082Y q11EdgeS004G002082P07LogArgument q11EdgeS004G002082P07AtanArgument q11EdgeS004G002082P07LogValue q11EdgeS004G002082P07AtanValue q11EdgeS004G002082P07
    q11EdgeS004G002082P07LogArgument_exact q11EdgeS004G002082P07AtanArgument_exact q11EdgeS004G002082P07LogValue_exact q11EdgeS004G002082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P07U = N3.frac (29764801446302468267) (26780268627429055625) := rfl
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
  have hInt17 : 0 < (26780268627429055625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26780268627429055624 rfl
  have hInt18 : (0 : Int) * 26780268627429055625 ≤ (29764801446302468267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29764801446302468267 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G002082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42848429803886489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42848429803886488 rfl
  have hInt22 : (0 : Int) * 42848429803886489 ≤ (24443772814000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24443772814000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G002082P07LogValue.lo = N3.frac (244731893581) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G002082P07LogValue.hi = N3.frac (489463787171) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (244731893581 : Int) * (1099511627776 : Int) = (244731893581 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P07LogValue.lo) = N3.frac (244731893581) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (489463787171 : Int) * (2199023255552 : Int) = (489463787171 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P07LogValue.hi) = N3.frac (489463787171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G002082P07AtanValue.lo = N3.frac (1205713167449) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G002082P07AtanValue.hi = N3.frac (1205713167451) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((244731893581 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-854779734195 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P07LogValue.lo) - (1 : Rat)) = N3.frac (-854779734195) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (26780268627429055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5889043350164613246440439808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29764801446302468267 : Int) * (-854779734195 : Int) * (5889043350164613246440439808000 : Int) = (-5088469813727475078167736458013 : Int) * 26780268627429055625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P07LogValue.lo) - (1 : Rat))) = N3.frac (-5088469813727475078167736458013) (5889043350164613246440439808000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24443772814000000 : Int) * (1205713167449 : Int) * (368065209385288327902527488 : Int) = (230251396437278874464734375 : Int) * 42848429803886489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G002082Y * q11EdgeS004G002082P07AtanValue.lo) = N3.frac (230251396437278874464734375) (368065209385288327902527488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5889043350164613246440439808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5889043350164613246440439808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5088469813727475078167736458013 : Int) * 368065209385288327902527488 + (230251396437278874464734375 : Int) * 5889043350164613246440439808000) * (5889043350164613246440439808000 : Int) = (-1404447470731013086731986458013 : Int) * 5889043350164613246440439808000 * 368065209385288327902527488 := rfl
  have hBridge57 : ((q11EdgeS004G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P07AtanValue.lo)) = N3.frac (-1404447470731013086731986458013) (5889043350164613246440439808000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((489463787171 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1709559468381 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1709559468381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (26780268627429055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (58890433501646132464404398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29764801446302468267 : Int) * (-1709559468381 : Int) * (58890433501646132464404398080000 : Int) = (-50884698137006867568660642365727 : Int) * 26780268627429055625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P07LogValue.hi) - (1 : Rat))) = N3.frac (-50884698137006867568660642365727) (58890433501646132464404398080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (24443772814000000 : Int) * (1205713167451 : Int) * (368065209385288327902527488 : Int) = (230251396437660808414953125 : Int) * 42848429803886489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G002082Y * q11EdgeS004G002082P07AtanValue.hi) = N3.frac (230251396437660808414953125) (368065209385288327902527488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (58890433501646132464404398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (58890433501646132464404398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-50884698137006867568660642365727 : Int) * 368065209385288327902527488 + (230251396437660808414953125 : Int) * 58890433501646132464404398080000) * (58890433501646132464404398080000 : Int) = (-14044474706981138222268142365727 : Int) * 58890433501646132464404398080000 * 368065209385288327902527488 := rfl
  have hBridge77 : ((q11EdgeS004G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P07AtanValue.hi)) = N3.frac (-14044474706981138222268142365727) (58890433501646132464404398080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5889043350164613246440439808000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-262216837753 : Int) * 5889043350164613246440439808000 ≤ (-1404447470731013086731986458013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1155641845622711216436162854912 rfl
  have hInt80 : (-1404447470731013086731986458013 : Int) * 1099511627776 < ((-262216837753 : Int)+1) * 5889043350164613246440439808000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4733401504541902030004276953087 rfl
  have hBridge81 : (rdn ((q11EdgeS004G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P07AtanValue.lo))) = N3.frac (-262216837753) 1099511627776 := root129_rdn_cert (-262216837753 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (58890433501646132464404398080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-262216837746 : Int)-1) * 58890433501646132464404398080000 < (-14044474706981138222268142365727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19945056133501201048357042126847 rfl
  have hInt84 : (-14044474706981138222268142365727 : Int) * 1099511627776 ≤ (-262216837746 : Int) * 58890433501646132464404398080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38945377368144931416047355953152 rfl
  have hBridge85 : (rup ((q11EdgeS004G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P07AtanValue.hi))) = N3.frac (-262216837746) 1099511627776 := root129_rup_cert (-262216837746 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G002082P07.g.lo = N3.frac (-262216837753) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-262216837753 : Int) * 1099511627776 = (-262216837753 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P07AtanValue.lo))) = q11EdgeS004G002082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G002082P07.g.hi = N3.frac (-131108418873) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-262216837746 : Int) * 549755813888 = (-131108418873 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P07AtanValue.hi))) = q11EdgeS004G002082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G002082P07.l.lo = N3.frac (244731893581) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (244731893581 : Int) * 1099511627776 = (244731893581 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P07LogValue.lo) = q11EdgeS004G002082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G002082P07.l.hi = N3.frac (489463787171) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (489463787171 : Int) * 2199023255552 = (489463787171 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P07LogValue.hi) = q11EdgeS004G002082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G002082P07.a.lo = N3.frac (1205713167449) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1205713167449 : Int) * 1099511627776 = (1205713167449 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G002082P07AtanValue.lo = q11EdgeS004G002082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G002082P07.a.hi = N3.frac (1205713167451) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1205713167451 : Int) * 1099511627776 = (1205713167451 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G002082P07AtanValue.hi = q11EdgeS004G002082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G002082P07_exact : edge (q11EdgeS004G002082X - pinnedEdge 7) q11EdgeS004G002082Y = q11EdgeS004G002082P07 := by
  rw [q11EdgeS004G002082P07U_exact]
  exact q11EdgeS004G002082P07AtU_exact

end Li2Lean.P0.Q11Data
end
