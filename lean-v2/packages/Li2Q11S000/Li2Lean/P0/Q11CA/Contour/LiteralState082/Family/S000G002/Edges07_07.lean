/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G002.Coordinates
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
def q11EdgeS000G002082P07U : Rat := ((200218017413165313563 : Rat) / 156250574487793825625)
def q11EdgeS000G002082P07LogArgument : Rat := ((40087725226771006370249471098612111754969 : Rat) / 24414242027765606733067133817872906640625)
def q11EdgeS000G002082P07AtanArgument : Rat := ((200218017413165313563 : Rat) / 686097596875000000)
theorem q11EdgeS000G002082P07U_exact : q11EdgeS000G002082X - pinnedEdge 7 = q11EdgeS000G002082P07U := by
  have hBridge1 : q11EdgeS000G002082X = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156250574487793825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999309695466939129 : Int) * 32 - (36 : Int) * 1250004595902350605000) * (156250574487793825625 : Int) = (200218017413165313563 : Int) * 1250004595902350605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G002082X - pinnedEdge 7) = N3.frac (200218017413165313563) (156250574487793825625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G002082P07U = N3.frac (200218017413165313563) (156250574487793825625) := rfl
  have hInt9 : (156250574487793825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156250574487793825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200218017413165313563 : Int) * 156250574487793825625 = (200218017413165313563 : Int) * 156250574487793825625 := rfl
  have hBridge12 : (q11EdgeS000G002082X - pinnedEdge 7) = q11EdgeS000G002082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G002082P07LogArgument_exact : q11EdgeS000G002082P07U ^ 2 + q11EdgeS000G002082Y ^ 2 = q11EdgeS000G002082P07LogArgument := by
  have hBridge1 : q11EdgeS000G002082P07U = N3.frac (200218017413165313563) (156250574487793825625) := rfl
  have hInt2 : (156250574487793825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156250574487793825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24414242027765606733067133817872906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200218017413165313563 : Int) * (200218017413165313563 : Int) * (24414242027765606733067133817872906640625 : Int) = (40087254496858568720239705473612111754969 : Int) * 156250574487793825625 * 156250574487793825625 := rfl
  have hBridge6 : (q11EdgeS000G002082P07U * q11EdgeS000G002082P07U) = N3.frac (40087254496858568720239705473612111754969) (24414242027765606733067133817872906640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P07U ^ 2) = (q11EdgeS000G002082P07U * q11EdgeS000G002082P07U) := pow_two q11EdgeS000G002082P07U
  have hBridge8 : (q11EdgeS000G002082P07U ^ 2) = N3.frac (40087254496858568720239705473612111754969) (24414242027765606733067133817872906640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt10 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1097756155000000 : Int) * (1097756155000000 : Int) * (62500459591079953236651862573754641 : Int) = (1205068575840384025000000000000 : Int) * 250000919180470121 * 250000919180470121 := rfl
  have hBridge14 : (q11EdgeS000G002082Y * q11EdgeS000G002082Y) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G002082Y ^ 2) = (q11EdgeS000G002082Y * q11EdgeS000G002082Y) := pow_two q11EdgeS000G002082Y
  have hBridge16 : (q11EdgeS000G002082Y ^ 2) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := hBridge15.trans hBridge14
  have hInt17 : (24414242027765606733067133817872906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24414242027765606733067133817872906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((40087254496858568720239705473612111754969 : Int) * 62500459591079953236651862573754641 + (1205068575840384025000000000000 : Int) * 24414242027765606733067133817872906640625) * (24414242027765606733067133817872906640625 : Int) = (40087725226771006370249471098612111754969 : Int) * 24414242027765606733067133817872906640625 * 62500459591079953236651862573754641 := rfl
  have hBridge21 : ((q11EdgeS000G002082P07U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = N3.frac (40087725226771006370249471098612111754969) (24414242027765606733067133817872906640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G002082P07LogArgument = N3.frac (40087725226771006370249471098612111754969) (24414242027765606733067133817872906640625) := rfl
  have hInt23 : (24414242027765606733067133817872906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24414242027765606733067133817872906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40087725226771006370249471098612111754969 : Int) * 24414242027765606733067133817872906640625 = (40087725226771006370249471098612111754969 : Int) * 24414242027765606733067133817872906640625 := rfl
  have hBridge26 : ((q11EdgeS000G002082P07U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = q11EdgeS000G002082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G002082P07AtanArgument_exact : q11EdgeS000G002082P07U / q11EdgeS000G002082Y = q11EdgeS000G002082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G002082P07U = N3.frac (200218017413165313563) (156250574487793825625) := rfl
  have hBridge2 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt3 : (156250574487793825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (686097596875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097756155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (200218017413165313563 : Int) * 250000919180470121 * (686097596875000000 : Int) = (200218017413165313563 : Int) * 156250574487793825625 * (1097756155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G002082P07U / q11EdgeS000G002082Y) = N3.frac (200218017413165313563) (686097596875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G002082P07AtanArgument = N3.frac (200218017413165313563) (686097596875000000) := rfl
  have hInt10 : (686097596875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (686097596875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200218017413165313563 : Int) * 686097596875000000 = (200218017413165313563 : Int) * 686097596875000000 := rfl
  have hBridge13 : (q11EdgeS000G002082P07U / q11EdgeS000G002082Y) = q11EdgeS000G002082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G002082P07LogK : Int := 1
def q11EdgeS000G002082P07LogDown : Rat := ((225672171021 : Rat) / 274877906944)
def q11EdgeS000G002082P07LogUp : Rat := ((902688684085 : Rat) / 1099511627776)
def q11EdgeS000G002082P07LogY : Rat := ((-49205735923 : Rat) / 500550077965)
theorem q11EdgeS000G002082P07LogK_exact : logRed q11EdgeS000G002082P07LogArgument = q11EdgeS000G002082P07LogK := by
  have hBridge1 : q11EdgeS000G002082P07LogArgument = N3.frac (40087725226771006370249471098612111754969) (24414242027765606733067133817872906640625) := rfl
  have hInt2 : (24414242027765606733067133817872906640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9465213526407890609799944866362367764254 : Int) * 40087725226771006370249471098612111754969 + (-15541702201028029549816437722417473283901 : Int) * 24414242027765606733067133817872906640625 = 1 := rfl
  have hBridge4 : q11EdgeS000G002082P07LogArgument.num = (40087725226771006370249471098612111754969 : Int) ∧ q11EdgeS000G002082P07LogArgument.den = (24414242027765606733067133817872906640625 : Nat) := N3.canonical hInt2 (9465213526407890609799944866362367764254) (-15541702201028029549816437722417473283901) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40087725226771006370249471098612111754969 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40087725226771006370249471098612111754969 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40087725226771006370249471098612111754969 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24414242027765606733067133817872906640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24414242027765606733067133817872906640625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24414242027765606733067133817872906640625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24414242027765606733067133817872906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24414242027765606733067133817872906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40087725226771006370249471098612111754969 : Int) * 1 * (24414242027765606733067133817872906640625 : Int) = (40087725226771006370249471098612111754969 : Int) * 24414242027765606733067133817872906640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G002082P07LogArgument / pow2z (0 : Int)) = N3.frac (40087725226771006370249471098612111754969) (24414242027765606733067133817872906640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24414242027765606733067133817872906640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24414242027765606733067133817872906640624 rfl
  have hInt41 : (4 : Int) * 24414242027765606733067133817872906640625 < (40087725226771006370249471098612111754969 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22606207569250592178479878024344708702406 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G002082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G002082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G002082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40087725226771006370249471098612111754969 : Int) - (Nat.log2 24414242027765606733067133817872906640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G002082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G002082P07LogDown_exact : rdn (q11EdgeS000G002082P07LogArgument / pow2z q11EdgeS000G002082P07LogK) = q11EdgeS000G002082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G002082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G002082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P07LogArgument = N3.frac (40087725226771006370249471098612111754969) (24414242027765606733067133817872906640625) := rfl
  have hInt10 : (24414242027765606733067133817872906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48828484055531213466134267635745813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40087725226771006370249471098612111754969 : Int) * 1 * (48828484055531213466134267635745813281250 : Int) = (40087725226771006370249471098612111754969 : Int) * 24414242027765606733067133817872906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P07LogArgument / pow2z q11EdgeS000G002082P07LogK) = N3.frac (40087725226771006370249471098612111754969) (48828484055531213466134267635745813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48828484055531213466134267635745813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902688684084 : Int) * 48828484055531213466134267635745813281250 ≤ (40087725226771006370249471098612111754969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19961281222218756267611979370856555793944 rfl
  have hInt18 : (40087725226771006370249471098612111754969 : Int) * 1099511627776 < ((902688684084 : Int)+1) * 48828484055531213466134267635745813281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28867202833312457198522288264889257487305 rfl
  have hBridge19 : (rdn (q11EdgeS000G002082P07LogArgument / pow2z q11EdgeS000G002082P07LogK)) = N3.frac (902688684084) 1099511627776 := root129_rdn_cert (902688684084 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082P07LogDown = N3.frac (225672171021) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902688684084 : Int) * 274877906944 = (225672171021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G002082P07LogArgument / pow2z q11EdgeS000G002082P07LogK)) = q11EdgeS000G002082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082P07LogUp_exact : rup (q11EdgeS000G002082P07LogArgument / pow2z q11EdgeS000G002082P07LogK) = q11EdgeS000G002082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G002082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G002082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P07LogArgument = N3.frac (40087725226771006370249471098612111754969) (24414242027765606733067133817872906640625) := rfl
  have hInt10 : (24414242027765606733067133817872906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48828484055531213466134267635745813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40087725226771006370249471098612111754969 : Int) * 1 * (48828484055531213466134267635745813281250 : Int) = (40087725226771006370249471098612111754969 : Int) * 24414242027765606733067133817872906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P07LogArgument / pow2z q11EdgeS000G002082P07LogK) = N3.frac (40087725226771006370249471098612111754969) (48828484055531213466134267635745813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48828484055531213466134267635745813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902688684085 : Int)-1) * 48828484055531213466134267635745813281250 < (40087725226771006370249471098612111754969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19961281222218756267611979370856555793943 rfl
  have hInt18 : (40087725226771006370249471098612111754969 : Int) * 1099511627776 ≤ (902688684085 : Int) * 48828484055531213466134267635745813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28867202833312457198522288264889257487306 rfl
  have hBridge19 : (rup (q11EdgeS000G002082P07LogArgument / pow2z q11EdgeS000G002082P07LogK)) = N3.frac (902688684085) 1099511627776 := root129_rup_cert (902688684085 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082P07LogUp = N3.frac (902688684085) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902688684085 : Int) * 1099511627776 = (902688684085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G002082P07LogArgument / pow2z q11EdgeS000G002082P07LogK)) = q11EdgeS000G002082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082P07LogY_exact : logCoordinate q11EdgeS000G002082P07LogDown = q11EdgeS000G002082P07LogY := by
  have hBridge1 : q11EdgeS000G002082P07LogDown = N3.frac (225672171021) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((225672171021 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-49205735923 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G002082P07LogDown - (1 : Rat)) = N3.frac (-49205735923) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((225672171021 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (500550077965 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G002082P07LogDown + (1 : Rat)) = N3.frac (500550077965) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-49205735923 : Int) * 274877906944 * (500550077965 : Int) = (-49205735923 : Int) * 274877906944 * (500550077965 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G002082P07LogDown - (1 : Rat)) / (q11EdgeS000G002082P07LogDown + (1 : Rat))) = N3.frac (-49205735923) (500550077965) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G002082P07LogDown = ((q11EdgeS000G002082P07LogDown - (1 : Rat)) / (q11EdgeS000G002082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G002082P07LogDown = N3.frac (-49205735923) (500550077965) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G002082P07LogY = N3.frac (-49205735923) (500550077965) := rfl
  have hInt23 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-49205735923 : Int) * 500550077965 = (-49205735923 : Int) * 500550077965 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G002082P07LogDown = q11EdgeS000G002082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G002082P07LogH0 : Rat := ((98065300253483220778492675911473416930457541591447506255991383303910552042061767057987127418650908022595730998424997316 : Rat) / 97748595994706774278084661990336953873667817717732350796676259740468337684520952298357320554204430765366477945810546875)
def q11EdgeS000G002082P07LogH1 : Rat := ((130804426315239804909965710584051367591780585297990539967244571522079957110593652681899193010529 : Rat) / 390135492030915275519550490782729279530463988229317666449035471302453249902478884429031913671875)
def q11EdgeS000G002082P07LogH2 : Rat := ((313588679241208619714434298318305943045974388235314479818044220377247776 : Rat) / 1557113947196198214943962619649019103067384523374586610715516888475796875)
def q11EdgeS000G002082P07LogH3 : Rat := ((894550563049296593026771115514054438705705985769 : Rat) / 6214773826219310796877533975913280460803425561875)
def q11EdgeS000G002082P07LogH4 : Rat := ((2777845026087959477910836 : Rat) / 24804487674525990275581275)
def q11EdgeS000G002082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082P07LogP1 : Rat := ((2421204447724012661929 : Rat) / 250550380550767578541225)
def q11EdgeS000G002082P07LogP2 : Rat := ((5862230977678541163017799131159516446001041 : Rat) / 62775493194134452493712464403164449099024500625)
def q11EdgeS000G002082P07LogP3 : Rat := ((14193659716740771055362931964814073765185180746218994281515068089 : Rat) / 15728423709052507221656188077262819222902873973480672835510271600765625)
def q11EdgeS000G002082P07LogP4 : Rat := ((34365752035653904579485515848003553931491553113538493787964865406335545029240573083681 : Rat) / 3940762545766820964843944351340699793237009982114319863121570417196497473762412974030625390625)
def q11EdgeS000G002082P07LogP5 : Rat := ((83206511678105775931289729914031052545144450583627609736213900057409756305333224761028451789052348879880649 : Rat) / 987359555502088629071562242326635897713816340583155058552285451923922602873949013114720409638428593589560383291015625)
def q11EdgeS000G002082P07LogP6 : Rat := ((201459976154629705231116048133724008475591494690426618196176015112589840558355097191572099923776517303259929680898493154306111921 : Rat) / 247383312371485028340984570610293351445584428258246798299165037977419080526392003298383930217801797513469643990336629385141663388086181640625)
theorem q11EdgeS000G002082P07LogH6_exact : hsum (q11EdgeS000G002082P07LogY ^ 2) 6 0 = q11EdgeS000G002082P07LogH6 := by
  have hBridge1 : q11EdgeS000G002082P07LogY = N3.frac (-49205735923) (500550077965) := rfl
  have hInt2 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49205735923 : Int) * (-49205735923 : Int) * (250550380550767578541225 : Int) = (2421204447724012661929 : Int) * 500550077965 * 500550077965 := rfl
  have hBridge6 : (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) = N3.frac (2421204447724012661929) (250550380550767578541225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P07LogY ^ 2) = (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) := pow_two q11EdgeS000G002082P07LogY
  have hBridge8 : (q11EdgeS000G002082P07LogY ^ 2) = N3.frac (2421204447724012661929) (250550380550767578541225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G002082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G002082P07LogH5_exact : hsum (q11EdgeS000G002082P07LogY ^ 2) 5 1 = q11EdgeS000G002082P07LogH5 := by
  have hBridge1 : q11EdgeS000G002082P07LogY = N3.frac (-49205735923) (500550077965) := rfl
  have hInt2 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49205735923 : Int) * (-49205735923 : Int) * (250550380550767578541225 : Int) = (2421204447724012661929 : Int) * 500550077965 * 500550077965 := rfl
  have hBridge6 : (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) = N3.frac (2421204447724012661929) (250550380550767578541225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P07LogY ^ 2) = (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) := pow_two q11EdgeS000G002082P07LogY
  have hBridge8 : (q11EdgeS000G002082P07LogY ^ 2) = N3.frac (2421204447724012661929) (250550380550767578541225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2421204447724012661929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 250550380550767578541225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G002082P07LogY ^ 2) * q11EdgeS000G002082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082P07LogY ^ 2) * q11EdgeS000G002082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082P07LogY ^ 2) * q11EdgeS000G002082P07LogH6)) = q11EdgeS000G002082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P07LogY ^ 2) 5 0 q11EdgeS000G002082P07LogH6 q11EdgeS000G002082P07LogH5 q11EdgeS000G002082P07LogH6_exact hBridge32
theorem q11EdgeS000G002082P07LogH4_exact : hsum (q11EdgeS000G002082P07LogY ^ 2) 4 2 = q11EdgeS000G002082P07LogH4 := by
  have hBridge1 : q11EdgeS000G002082P07LogY = N3.frac (-49205735923) (500550077965) := rfl
  have hInt2 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49205735923 : Int) * (-49205735923 : Int) * (250550380550767578541225 : Int) = (2421204447724012661929 : Int) * 500550077965 * 500550077965 := rfl
  have hBridge6 : (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) = N3.frac (2421204447724012661929) (250550380550767578541225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P07LogY ^ 2) = (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) := pow_two q11EdgeS000G002082P07LogY
  have hBridge8 : (q11EdgeS000G002082P07LogY ^ 2) = N3.frac (2421204447724012661929) (250550380550767578541225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P07LogH4 = N3.frac (2777845026087959477910836) (24804487674525990275581275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2756054186058443363953475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2421204447724012661929 : Int) * (1 : Int) * (2756054186058443363953475 : Int) = (2421204447724012661929 : Int) * 250550380550767578541225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G002082P07LogY ^ 2) * q11EdgeS000G002082P07LogH5) = N3.frac (2421204447724012661929) (2756054186058443363953475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2756054186058443363953475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24804487674525990275581275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2756054186058443363953475 + (2421204447724012661929 : Int) * 9) * (24804487674525990275581275 : Int) = (2777845026087959477910836 : Int) * 9 * 2756054186058443363953475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082P07LogY ^ 2) * q11EdgeS000G002082P07LogH5)) = N3.frac (2777845026087959477910836) (24804487674525990275581275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24804487674525990275581275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24804487674525990275581275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2777845026087959477910836 : Int) * 24804487674525990275581275 = (2777845026087959477910836 : Int) * 24804487674525990275581275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082P07LogY ^ 2) * q11EdgeS000G002082P07LogH5)) = q11EdgeS000G002082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P07LogY ^ 2) 4 1 q11EdgeS000G002082P07LogH5 q11EdgeS000G002082P07LogH4 q11EdgeS000G002082P07LogH5_exact hBridge32
theorem q11EdgeS000G002082P07LogH3_exact : hsum (q11EdgeS000G002082P07LogY ^ 2) 3 3 = q11EdgeS000G002082P07LogH3 := by
  have hBridge1 : q11EdgeS000G002082P07LogY = N3.frac (-49205735923) (500550077965) := rfl
  have hInt2 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49205735923 : Int) * (-49205735923 : Int) * (250550380550767578541225 : Int) = (2421204447724012661929 : Int) * 500550077965 * 500550077965 := rfl
  have hBridge6 : (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) = N3.frac (2421204447724012661929) (250550380550767578541225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P07LogY ^ 2) = (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) := pow_two q11EdgeS000G002082P07LogY
  have hBridge8 : (q11EdgeS000G002082P07LogY ^ 2) = N3.frac (2421204447724012661929) (250550380550767578541225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P07LogH3 = N3.frac (894550563049296593026771115514054438705705985769) (6214773826219310796877533975913280460803425561875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P07LogH4 = N3.frac (2777845026087959477910836) (24804487674525990275581275) := rfl
  have hInt19 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24804487674525990275581275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6214773826219310796877533975913280460803425561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2421204447724012661929 : Int) * (2777845026087959477910836 : Int) * (6214773826219310796877533975913280460803425561875 : Int) = (6725730732252193472837690383585801448073762644 : Int) * 250550380550767578541225 * 24804487674525990275581275 := rfl
  have hBridge23 : ((q11EdgeS000G002082P07LogY ^ 2) * q11EdgeS000G002082P07LogH4) = N3.frac (6725730732252193472837690383585801448073762644) (6214773826219310796877533975913280460803425561875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6214773826219310796877533975913280460803425561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6214773826219310796877533975913280460803425561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6214773826219310796877533975913280460803425561875 + (6725730732252193472837690383585801448073762644 : Int) * 7) * (6214773826219310796877533975913280460803425561875 : Int) = (894550563049296593026771115514054438705705985769 : Int) * 7 * 6214773826219310796877533975913280460803425561875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082P07LogY ^ 2) * q11EdgeS000G002082P07LogH4)) = N3.frac (894550563049296593026771115514054438705705985769) (6214773826219310796877533975913280460803425561875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6214773826219310796877533975913280460803425561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6214773826219310796877533975913280460803425561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (894550563049296593026771115514054438705705985769 : Int) * 6214773826219310796877533975913280460803425561875 = (894550563049296593026771115514054438705705985769 : Int) * 6214773826219310796877533975913280460803425561875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082P07LogY ^ 2) * q11EdgeS000G002082P07LogH4)) = q11EdgeS000G002082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P07LogY ^ 2) 3 2 q11EdgeS000G002082P07LogH4 q11EdgeS000G002082P07LogH3 q11EdgeS000G002082P07LogH4_exact hBridge32
theorem q11EdgeS000G002082P07LogH2_exact : hsum (q11EdgeS000G002082P07LogY ^ 2) 2 4 = q11EdgeS000G002082P07LogH2 := by
  have hBridge1 : q11EdgeS000G002082P07LogY = N3.frac (-49205735923) (500550077965) := rfl
  have hInt2 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49205735923 : Int) * (-49205735923 : Int) * (250550380550767578541225 : Int) = (2421204447724012661929 : Int) * 500550077965 * 500550077965 := rfl
  have hBridge6 : (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) = N3.frac (2421204447724012661929) (250550380550767578541225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P07LogY ^ 2) = (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) := pow_two q11EdgeS000G002082P07LogY
  have hBridge8 : (q11EdgeS000G002082P07LogY ^ 2) = N3.frac (2421204447724012661929) (250550380550767578541225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P07LogH2 = N3.frac (313588679241208619714434298318305943045974388235314479818044220377247776) (1557113947196198214943962619649019103067384523374586610715516888475796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P07LogH3 = N3.frac (894550563049296593026771115514054438705705985769) (6214773826219310796877533975913280460803425561875) := rfl
  have hInt19 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6214773826219310796877533975913280460803425561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1557113947196198214943962619649019103067384523374586610715516888475796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2421204447724012661929 : Int) * (894550563049296593026771115514054438705705985769 : Int) * (1557113947196198214943962619649019103067384523374586610715516888475796875 : Int) = (2165889801968976725641774388502122432497483560397157674940842682088401 : Int) * 250550380550767578541225 * 6214773826219310796877533975913280460803425561875 := rfl
  have hBridge23 : ((q11EdgeS000G002082P07LogY ^ 2) * q11EdgeS000G002082P07LogH3) = N3.frac (2165889801968976725641774388502122432497483560397157674940842682088401) (1557113947196198214943962619649019103067384523374586610715516888475796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1557113947196198214943962619649019103067384523374586610715516888475796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1557113947196198214943962619649019103067384523374586610715516888475796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1557113947196198214943962619649019103067384523374586610715516888475796875 + (2165889801968976725641774388502122432497483560397157674940842682088401 : Int) * 5) * (1557113947196198214943962619649019103067384523374586610715516888475796875 : Int) = (313588679241208619714434298318305943045974388235314479818044220377247776 : Int) * 5 * 1557113947196198214943962619649019103067384523374586610715516888475796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082P07LogY ^ 2) * q11EdgeS000G002082P07LogH3)) = N3.frac (313588679241208619714434298318305943045974388235314479818044220377247776) (1557113947196198214943962619649019103067384523374586610715516888475796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1557113947196198214943962619649019103067384523374586610715516888475796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1557113947196198214943962619649019103067384523374586610715516888475796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (313588679241208619714434298318305943045974388235314479818044220377247776 : Int) * 1557113947196198214943962619649019103067384523374586610715516888475796875 = (313588679241208619714434298318305943045974388235314479818044220377247776 : Int) * 1557113947196198214943962619649019103067384523374586610715516888475796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082P07LogY ^ 2) * q11EdgeS000G002082P07LogH3)) = q11EdgeS000G002082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P07LogY ^ 2) 2 3 q11EdgeS000G002082P07LogH3 q11EdgeS000G002082P07LogH2 q11EdgeS000G002082P07LogH3_exact hBridge32
theorem q11EdgeS000G002082P07LogH1_exact : hsum (q11EdgeS000G002082P07LogY ^ 2) 1 5 = q11EdgeS000G002082P07LogH1 := by
  have hBridge1 : q11EdgeS000G002082P07LogY = N3.frac (-49205735923) (500550077965) := rfl
  have hInt2 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49205735923 : Int) * (-49205735923 : Int) * (250550380550767578541225 : Int) = (2421204447724012661929 : Int) * 500550077965 * 500550077965 := rfl
  have hBridge6 : (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) = N3.frac (2421204447724012661929) (250550380550767578541225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P07LogY ^ 2) = (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) := pow_two q11EdgeS000G002082P07LogY
  have hBridge8 : (q11EdgeS000G002082P07LogY ^ 2) = N3.frac (2421204447724012661929) (250550380550767578541225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P07LogH1 = N3.frac (130804426315239804909965710584051367591780585297990539967244571522079957110593652681899193010529) (390135492030915275519550490782729279530463988229317666449035471302453249902478884429031913671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P07LogH2 = N3.frac (313588679241208619714434298318305943045974388235314479818044220377247776) (1557113947196198214943962619649019103067384523374586610715516888475796875) := rfl
  have hInt19 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1557113947196198214943962619649019103067384523374586610715516888475796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (390135492030915275519550490782729279530463988229317666449035471302453249902478884429031913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2421204447724012661929 : Int) * (313588679241208619714434298318305943045974388235314479818044220377247776 : Int) * (390135492030915275519550490782729279530463988229317666449035471302453249902478884429031913671875 : Int) = (759262304934713070115546989808274414959255888217984484232747754595540476434024538888555119904 : Int) * 250550380550767578541225 * 1557113947196198214943962619649019103067384523374586610715516888475796875 := rfl
  have hBridge23 : ((q11EdgeS000G002082P07LogY ^ 2) * q11EdgeS000G002082P07LogH2) = N3.frac (759262304934713070115546989808274414959255888217984484232747754595540476434024538888555119904) (390135492030915275519550490782729279530463988229317666449035471302453249902478884429031913671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (390135492030915275519550490782729279530463988229317666449035471302453249902478884429031913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (390135492030915275519550490782729279530463988229317666449035471302453249902478884429031913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 390135492030915275519550490782729279530463988229317666449035471302453249902478884429031913671875 + (759262304934713070115546989808274414959255888217984484232747754595540476434024538888555119904 : Int) * 3) * (390135492030915275519550490782729279530463988229317666449035471302453249902478884429031913671875 : Int) = (130804426315239804909965710584051367591780585297990539967244571522079957110593652681899193010529 : Int) * 3 * 390135492030915275519550490782729279530463988229317666449035471302453249902478884429031913671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082P07LogY ^ 2) * q11EdgeS000G002082P07LogH2)) = N3.frac (130804426315239804909965710584051367591780585297990539967244571522079957110593652681899193010529) (390135492030915275519550490782729279530463988229317666449035471302453249902478884429031913671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (390135492030915275519550490782729279530463988229317666449035471302453249902478884429031913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (390135492030915275519550490782729279530463988229317666449035471302453249902478884429031913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130804426315239804909965710584051367591780585297990539967244571522079957110593652681899193010529 : Int) * 390135492030915275519550490782729279530463988229317666449035471302453249902478884429031913671875 = (130804426315239804909965710584051367591780585297990539967244571522079957110593652681899193010529 : Int) * 390135492030915275519550490782729279530463988229317666449035471302453249902478884429031913671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082P07LogY ^ 2) * q11EdgeS000G002082P07LogH2)) = q11EdgeS000G002082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P07LogY ^ 2) 1 4 q11EdgeS000G002082P07LogH2 q11EdgeS000G002082P07LogH1 q11EdgeS000G002082P07LogH2_exact hBridge32
theorem q11EdgeS000G002082P07LogH0_exact : hsum (q11EdgeS000G002082P07LogY ^ 2) 0 6 = q11EdgeS000G002082P07LogH0 := by
  have hBridge1 : q11EdgeS000G002082P07LogY = N3.frac (-49205735923) (500550077965) := rfl
  have hInt2 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49205735923 : Int) * (-49205735923 : Int) * (250550380550767578541225 : Int) = (2421204447724012661929 : Int) * 500550077965 * 500550077965 := rfl
  have hBridge6 : (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) = N3.frac (2421204447724012661929) (250550380550767578541225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P07LogY ^ 2) = (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) := pow_two q11EdgeS000G002082P07LogY
  have hBridge8 : (q11EdgeS000G002082P07LogY ^ 2) = N3.frac (2421204447724012661929) (250550380550767578541225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P07LogH0 = N3.frac (98065300253483220778492675911473416930457541591447506255991383303910552042061767057987127418650908022595730998424997316) (97748595994706774278084661990336953873667817717732350796676259740468337684520952298357320554204430765366477945810546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P07LogH1 = N3.frac (130804426315239804909965710584051367591780585297990539967244571522079957110593652681899193010529) (390135492030915275519550490782729279530463988229317666449035471302453249902478884429031913671875) := rfl
  have hInt19 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (390135492030915275519550490782729279530463988229317666449035471302453249902478884429031913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97748595994706774278084661990336953873667817717732350796676259740468337684520952298357320554204430765366477945810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2421204447724012661929 : Int) * (130804426315239804909965710584051367591780585297990539967244571522079957110593652681899193010529 : Int) * (97748595994706774278084661990336953873667817717732350796676259740468337684520952298357320554204430765366477945810546875 : Int) = (316704258776446500408013921136463056789723873715155459315123563442214357540814759629806864446477257229253052614450441 : Int) * 250550380550767578541225 * 390135492030915275519550490782729279530463988229317666449035471302453249902478884429031913671875 := rfl
  have hBridge23 : ((q11EdgeS000G002082P07LogY ^ 2) * q11EdgeS000G002082P07LogH1) = N3.frac (316704258776446500408013921136463056789723873715155459315123563442214357540814759629806864446477257229253052614450441) (97748595994706774278084661990336953873667817717732350796676259740468337684520952298357320554204430765366477945810546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97748595994706774278084661990336953873667817717732350796676259740468337684520952298357320554204430765366477945810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (97748595994706774278084661990336953873667817717732350796676259740468337684520952298357320554204430765366477945810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97748595994706774278084661990336953873667817717732350796676259740468337684520952298357320554204430765366477945810546875 + (316704258776446500408013921136463056789723873715155459315123563442214357540814759629806864446477257229253052614450441 : Int) * 1) * (97748595994706774278084661990336953873667817717732350796676259740468337684520952298357320554204430765366477945810546875 : Int) = (98065300253483220778492675911473416930457541591447506255991383303910552042061767057987127418650908022595730998424997316 : Int) * 1 * 97748595994706774278084661990336953873667817717732350796676259740468337684520952298357320554204430765366477945810546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082P07LogY ^ 2) * q11EdgeS000G002082P07LogH1)) = N3.frac (98065300253483220778492675911473416930457541591447506255991383303910552042061767057987127418650908022595730998424997316) (97748595994706774278084661990336953873667817717732350796676259740468337684520952298357320554204430765366477945810546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97748595994706774278084661990336953873667817717732350796676259740468337684520952298357320554204430765366477945810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97748595994706774278084661990336953873667817717732350796676259740468337684520952298357320554204430765366477945810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98065300253483220778492675911473416930457541591447506255991383303910552042061767057987127418650908022595730998424997316 : Int) * 97748595994706774278084661990336953873667817717732350796676259740468337684520952298357320554204430765366477945810546875 = (98065300253483220778492675911473416930457541591447506255991383303910552042061767057987127418650908022595730998424997316 : Int) * 97748595994706774278084661990336953873667817717732350796676259740468337684520952298357320554204430765366477945810546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082P07LogY ^ 2) * q11EdgeS000G002082P07LogH1)) = q11EdgeS000G002082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P07LogY ^ 2) 0 5 q11EdgeS000G002082P07LogH1 q11EdgeS000G002082P07LogH0 q11EdgeS000G002082P07LogH1_exact hBridge32
theorem q11EdgeS000G002082P07LogP0_exact : (q11EdgeS000G002082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G002082P07LogP0 := by
  have hBridge1 : q11EdgeS000G002082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G002082P07LogP1_exact : (q11EdgeS000G002082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G002082P07LogP1 := by
  have hBridge1 : q11EdgeS000G002082P07LogP1 = N3.frac (2421204447724012661929) (250550380550767578541225) := rfl
  have hBridge2 : q11EdgeS000G002082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082P07LogY = N3.frac (-49205735923) (500550077965) := rfl
  have hInt4 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49205735923 : Int) * (-49205735923 : Int) * (250550380550767578541225 : Int) = (2421204447724012661929 : Int) * 500550077965 * 500550077965 := rfl
  have hBridge8 : (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) = N3.frac (2421204447724012661929) (250550380550767578541225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P07LogY ^ 2) = (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) := pow_two q11EdgeS000G002082P07LogY
  have hBridge10 : (q11EdgeS000G002082P07LogY ^ 2) = N3.frac (2421204447724012661929) (250550380550767578541225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2421204447724012661929 : Int) * (250550380550767578541225 : Int) = (2421204447724012661929 : Int) * 1 * 250550380550767578541225 := rfl
  have hBridge15 : (q11EdgeS000G002082P07LogP0 * (q11EdgeS000G002082P07LogY ^ 2)) = N3.frac (2421204447724012661929) (250550380550767578541225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2421204447724012661929 : Int) * 250550380550767578541225 = (2421204447724012661929 : Int) * 250550380550767578541225 := rfl
  have hBridge19 : (q11EdgeS000G002082P07LogP0 * (q11EdgeS000G002082P07LogY ^ 2)) = q11EdgeS000G002082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P07LogY ^ 2) 0 q11EdgeS000G002082P07LogP0 q11EdgeS000G002082P07LogP1 q11EdgeS000G002082P07LogP0_exact hBridge19
theorem q11EdgeS000G002082P07LogP2_exact : (q11EdgeS000G002082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G002082P07LogP2 := by
  have hBridge1 : q11EdgeS000G002082P07LogP2 = N3.frac (5862230977678541163017799131159516446001041) (62775493194134452493712464403164449099024500625) := rfl
  have hBridge2 : q11EdgeS000G002082P07LogP1 = N3.frac (2421204447724012661929) (250550380550767578541225) := rfl
  have hBridge3 : q11EdgeS000G002082P07LogY = N3.frac (-49205735923) (500550077965) := rfl
  have hInt4 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49205735923 : Int) * (-49205735923 : Int) * (250550380550767578541225 : Int) = (2421204447724012661929 : Int) * 500550077965 * 500550077965 := rfl
  have hBridge8 : (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) = N3.frac (2421204447724012661929) (250550380550767578541225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P07LogY ^ 2) = (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) := pow_two q11EdgeS000G002082P07LogY
  have hBridge10 : (q11EdgeS000G002082P07LogY ^ 2) = N3.frac (2421204447724012661929) (250550380550767578541225) := hBridge9.trans hBridge8
  have hInt11 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62775493194134452493712464403164449099024500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2421204447724012661929 : Int) * (2421204447724012661929 : Int) * (62775493194134452493712464403164449099024500625 : Int) = (5862230977678541163017799131159516446001041 : Int) * 250550380550767578541225 * 250550380550767578541225 := rfl
  have hBridge15 : (q11EdgeS000G002082P07LogP1 * (q11EdgeS000G002082P07LogY ^ 2)) = N3.frac (5862230977678541163017799131159516446001041) (62775493194134452493712464403164449099024500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62775493194134452493712464403164449099024500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62775493194134452493712464403164449099024500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5862230977678541163017799131159516446001041 : Int) * 62775493194134452493712464403164449099024500625 = (5862230977678541163017799131159516446001041 : Int) * 62775493194134452493712464403164449099024500625 := rfl
  have hBridge19 : (q11EdgeS000G002082P07LogP1 * (q11EdgeS000G002082P07LogY ^ 2)) = q11EdgeS000G002082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P07LogY ^ 2) 1 q11EdgeS000G002082P07LogP1 q11EdgeS000G002082P07LogP2 q11EdgeS000G002082P07LogP1_exact hBridge19
theorem q11EdgeS000G002082P07LogP3_exact : (q11EdgeS000G002082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G002082P07LogP3 := by
  have hBridge1 : q11EdgeS000G002082P07LogP3 = N3.frac (14193659716740771055362931964814073765185180746218994281515068089) (15728423709052507221656188077262819222902873973480672835510271600765625) := rfl
  have hBridge2 : q11EdgeS000G002082P07LogP2 = N3.frac (5862230977678541163017799131159516446001041) (62775493194134452493712464403164449099024500625) := rfl
  have hBridge3 : q11EdgeS000G002082P07LogY = N3.frac (-49205735923) (500550077965) := rfl
  have hInt4 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49205735923 : Int) * (-49205735923 : Int) * (250550380550767578541225 : Int) = (2421204447724012661929 : Int) * 500550077965 * 500550077965 := rfl
  have hBridge8 : (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) = N3.frac (2421204447724012661929) (250550380550767578541225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P07LogY ^ 2) = (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) := pow_two q11EdgeS000G002082P07LogY
  have hBridge10 : (q11EdgeS000G002082P07LogY ^ 2) = N3.frac (2421204447724012661929) (250550380550767578541225) := hBridge9.trans hBridge8
  have hInt11 : (62775493194134452493712464403164449099024500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15728423709052507221656188077262819222902873973480672835510271600765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5862230977678541163017799131159516446001041 : Int) * (2421204447724012661929 : Int) * (15728423709052507221656188077262819222902873973480672835510271600765625 : Int) = (14193659716740771055362931964814073765185180746218994281515068089 : Int) * 62775493194134452493712464403164449099024500625 * 250550380550767578541225 := rfl
  have hBridge15 : (q11EdgeS000G002082P07LogP2 * (q11EdgeS000G002082P07LogY ^ 2)) = N3.frac (14193659716740771055362931964814073765185180746218994281515068089) (15728423709052507221656188077262819222902873973480672835510271600765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15728423709052507221656188077262819222902873973480672835510271600765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15728423709052507221656188077262819222902873973480672835510271600765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14193659716740771055362931964814073765185180746218994281515068089 : Int) * 15728423709052507221656188077262819222902873973480672835510271600765625 = (14193659716740771055362931964814073765185180746218994281515068089 : Int) * 15728423709052507221656188077262819222902873973480672835510271600765625 := rfl
  have hBridge19 : (q11EdgeS000G002082P07LogP2 * (q11EdgeS000G002082P07LogY ^ 2)) = q11EdgeS000G002082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P07LogY ^ 2) 2 q11EdgeS000G002082P07LogP2 q11EdgeS000G002082P07LogP3 q11EdgeS000G002082P07LogP2_exact hBridge19
theorem q11EdgeS000G002082P07LogP4_exact : (q11EdgeS000G002082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G002082P07LogP4 := by
  have hBridge1 : q11EdgeS000G002082P07LogP4 = N3.frac (34365752035653904579485515848003553931491553113538493787964865406335545029240573083681) (3940762545766820964843944351340699793237009982114319863121570417196497473762412974030625390625) := rfl
  have hBridge2 : q11EdgeS000G002082P07LogP3 = N3.frac (14193659716740771055362931964814073765185180746218994281515068089) (15728423709052507221656188077262819222902873973480672835510271600765625) := rfl
  have hBridge3 : q11EdgeS000G002082P07LogY = N3.frac (-49205735923) (500550077965) := rfl
  have hInt4 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49205735923 : Int) * (-49205735923 : Int) * (250550380550767578541225 : Int) = (2421204447724012661929 : Int) * 500550077965 * 500550077965 := rfl
  have hBridge8 : (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) = N3.frac (2421204447724012661929) (250550380550767578541225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P07LogY ^ 2) = (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) := pow_two q11EdgeS000G002082P07LogY
  have hBridge10 : (q11EdgeS000G002082P07LogY ^ 2) = N3.frac (2421204447724012661929) (250550380550767578541225) := hBridge9.trans hBridge8
  have hInt11 : (15728423709052507221656188077262819222902873973480672835510271600765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3940762545766820964843944351340699793237009982114319863121570417196497473762412974030625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14193659716740771055362931964814073765185180746218994281515068089 : Int) * (2421204447724012661929 : Int) * (3940762545766820964843944351340699793237009982114319863121570417196497473762412974030625390625 : Int) = (34365752035653904579485515848003553931491553113538493787964865406335545029240573083681 : Int) * 15728423709052507221656188077262819222902873973480672835510271600765625 * 250550380550767578541225 := rfl
  have hBridge15 : (q11EdgeS000G002082P07LogP3 * (q11EdgeS000G002082P07LogY ^ 2)) = N3.frac (34365752035653904579485515848003553931491553113538493787964865406335545029240573083681) (3940762545766820964843944351340699793237009982114319863121570417196497473762412974030625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3940762545766820964843944351340699793237009982114319863121570417196497473762412974030625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3940762545766820964843944351340699793237009982114319863121570417196497473762412974030625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34365752035653904579485515848003553931491553113538493787964865406335545029240573083681 : Int) * 3940762545766820964843944351340699793237009982114319863121570417196497473762412974030625390625 = (34365752035653904579485515848003553931491553113538493787964865406335545029240573083681 : Int) * 3940762545766820964843944351340699793237009982114319863121570417196497473762412974030625390625 := rfl
  have hBridge19 : (q11EdgeS000G002082P07LogP3 * (q11EdgeS000G002082P07LogY ^ 2)) = q11EdgeS000G002082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P07LogY ^ 2) 3 q11EdgeS000G002082P07LogP3 q11EdgeS000G002082P07LogP4 q11EdgeS000G002082P07LogP3_exact hBridge19
theorem q11EdgeS000G002082P07LogP5_exact : (q11EdgeS000G002082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G002082P07LogP5 := by
  have hBridge1 : q11EdgeS000G002082P07LogP5 = N3.frac (83206511678105775931289729914031052545144450583627609736213900057409756305333224761028451789052348879880649) (987359555502088629071562242326635897713816340583155058552285451923922602873949013114720409638428593589560383291015625) := rfl
  have hBridge2 : q11EdgeS000G002082P07LogP4 = N3.frac (34365752035653904579485515848003553931491553113538493787964865406335545029240573083681) (3940762545766820964843944351340699793237009982114319863121570417196497473762412974030625390625) := rfl
  have hBridge3 : q11EdgeS000G002082P07LogY = N3.frac (-49205735923) (500550077965) := rfl
  have hInt4 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49205735923 : Int) * (-49205735923 : Int) * (250550380550767578541225 : Int) = (2421204447724012661929 : Int) * 500550077965 * 500550077965 := rfl
  have hBridge8 : (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) = N3.frac (2421204447724012661929) (250550380550767578541225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P07LogY ^ 2) = (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) := pow_two q11EdgeS000G002082P07LogY
  have hBridge10 : (q11EdgeS000G002082P07LogY ^ 2) = N3.frac (2421204447724012661929) (250550380550767578541225) := hBridge9.trans hBridge8
  have hInt11 : (3940762545766820964843944351340699793237009982114319863121570417196497473762412974030625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (987359555502088629071562242326635897713816340583155058552285451923922602873949013114720409638428593589560383291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34365752035653904579485515848003553931491553113538493787964865406335545029240573083681 : Int) * (2421204447724012661929 : Int) * (987359555502088629071562242326635897713816340583155058552285451923922602873949013114720409638428593589560383291015625 : Int) = (83206511678105775931289729914031052545144450583627609736213900057409756305333224761028451789052348879880649 : Int) * 3940762545766820964843944351340699793237009982114319863121570417196497473762412974030625390625 * 250550380550767578541225 := rfl
  have hBridge15 : (q11EdgeS000G002082P07LogP4 * (q11EdgeS000G002082P07LogY ^ 2)) = N3.frac (83206511678105775931289729914031052545144450583627609736213900057409756305333224761028451789052348879880649) (987359555502088629071562242326635897713816340583155058552285451923922602873949013114720409638428593589560383291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (987359555502088629071562242326635897713816340583155058552285451923922602873949013114720409638428593589560383291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (987359555502088629071562242326635897713816340583155058552285451923922602873949013114720409638428593589560383291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83206511678105775931289729914031052545144450583627609736213900057409756305333224761028451789052348879880649 : Int) * 987359555502088629071562242326635897713816340583155058552285451923922602873949013114720409638428593589560383291015625 = (83206511678105775931289729914031052545144450583627609736213900057409756305333224761028451789052348879880649 : Int) * 987359555502088629071562242326635897713816340583155058552285451923922602873949013114720409638428593589560383291015625 := rfl
  have hBridge19 : (q11EdgeS000G002082P07LogP4 * (q11EdgeS000G002082P07LogY ^ 2)) = q11EdgeS000G002082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P07LogY ^ 2) 4 q11EdgeS000G002082P07LogP4 q11EdgeS000G002082P07LogP5 q11EdgeS000G002082P07LogP4_exact hBridge19
theorem q11EdgeS000G002082P07LogP6_exact : (q11EdgeS000G002082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G002082P07LogP6 := by
  have hBridge1 : q11EdgeS000G002082P07LogP6 = N3.frac (201459976154629705231116048133724008475591494690426618196176015112589840558355097191572099923776517303259929680898493154306111921) (247383312371485028340984570610293351445584428258246798299165037977419080526392003298383930217801797513469643990336629385141663388086181640625) := rfl
  have hBridge2 : q11EdgeS000G002082P07LogP5 = N3.frac (83206511678105775931289729914031052545144450583627609736213900057409756305333224761028451789052348879880649) (987359555502088629071562242326635897713816340583155058552285451923922602873949013114720409638428593589560383291015625) := rfl
  have hBridge3 : q11EdgeS000G002082P07LogY = N3.frac (-49205735923) (500550077965) := rfl
  have hInt4 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49205735923 : Int) * (-49205735923 : Int) * (250550380550767578541225 : Int) = (2421204447724012661929 : Int) * 500550077965 * 500550077965 := rfl
  have hBridge8 : (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) = N3.frac (2421204447724012661929) (250550380550767578541225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P07LogY ^ 2) = (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) := pow_two q11EdgeS000G002082P07LogY
  have hBridge10 : (q11EdgeS000G002082P07LogY ^ 2) = N3.frac (2421204447724012661929) (250550380550767578541225) := hBridge9.trans hBridge8
  have hInt11 : (987359555502088629071562242326635897713816340583155058552285451923922602873949013114720409638428593589560383291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (247383312371485028340984570610293351445584428258246798299165037977419080526392003298383930217801797513469643990336629385141663388086181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83206511678105775931289729914031052545144450583627609736213900057409756305333224761028451789052348879880649 : Int) * (2421204447724012661929 : Int) * (247383312371485028340984570610293351445584428258246798299165037977419080526392003298383930217801797513469643990336629385141663388086181640625 : Int) = (201459976154629705231116048133724008475591494690426618196176015112589840558355097191572099923776517303259929680898493154306111921 : Int) * 987359555502088629071562242326635897713816340583155058552285451923922602873949013114720409638428593589560383291015625 * 250550380550767578541225 := rfl
  have hBridge15 : (q11EdgeS000G002082P07LogP5 * (q11EdgeS000G002082P07LogY ^ 2)) = N3.frac (201459976154629705231116048133724008475591494690426618196176015112589840558355097191572099923776517303259929680898493154306111921) (247383312371485028340984570610293351445584428258246798299165037977419080526392003298383930217801797513469643990336629385141663388086181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (247383312371485028340984570610293351445584428258246798299165037977419080526392003298383930217801797513469643990336629385141663388086181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (247383312371485028340984570610293351445584428258246798299165037977419080526392003298383930217801797513469643990336629385141663388086181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (201459976154629705231116048133724008475591494690426618196176015112589840558355097191572099923776517303259929680898493154306111921 : Int) * 247383312371485028340984570610293351445584428258246798299165037977419080526392003298383930217801797513469643990336629385141663388086181640625 = (201459976154629705231116048133724008475591494690426618196176015112589840558355097191572099923776517303259929680898493154306111921 : Int) * 247383312371485028340984570610293351445584428258246798299165037977419080526392003298383930217801797513469643990336629385141663388086181640625 := rfl
  have hBridge19 : (q11EdgeS000G002082P07LogP5 * (q11EdgeS000G002082P07LogY ^ 2)) = q11EdgeS000G002082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P07LogY ^ 2) 5 q11EdgeS000G002082P07LogP5 q11EdgeS000G002082P07LogP6 q11EdgeS000G002082P07LogP5_exact hBridge19
def q11EdgeS000G002082P07LogPositive : QI := ⟨((17039115605 : Rat) / 34359738368), ((272625849681 : Rat) / 549755813888)⟩
theorem q11EdgeS000G002082P07LogPositive_exact : logPos q11EdgeS000G002082P07LogArgument q11EdgeS000G002082P07LogK = q11EdgeS000G002082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G002082P07LogArgument q11EdgeS000G002082P07LogK q11EdgeS000G002082P07LogDown q11EdgeS000G002082P07LogUp q11EdgeS000G002082P07LogY q11EdgeS000G002082P07LogH0 q11EdgeS000G002082P07LogP6 q11EdgeS000G002082P07LogPositive
    q11EdgeS000G002082P07LogDown_exact q11EdgeS000G002082P07LogUp_exact q11EdgeS000G002082P07LogY_exact q11EdgeS000G002082P07LogH0_exact q11EdgeS000G002082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P07LogDown = N3.frac (225672171021) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G002082P07LogUp = N3.frac (902688684085) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082P07LogY = N3.frac (-49205735923) (500550077965) := rfl
  have hBridge7 : q11EdgeS000G002082P07LogH0 = N3.frac (98065300253483220778492675911473416930457541591447506255991383303910552042061767057987127418650908022595730998424997316) (97748595994706774278084661990336953873667817717732350796676259740468337684520952298357320554204430765366477945810546875) := rfl
  have hBridge8 : q11EdgeS000G002082P07LogP6 = N3.frac (201459976154629705231116048133724008475591494690426618196176015112589840558355097191572099923776517303259929680898493154306111921) (247383312371485028340984570610293351445584428258246798299165037977419080526392003298383930217801797513469643990336629385141663388086181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (225672171021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225672171020 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G002082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (500550077965 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500550077964 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-49205735923 : Int) * 1 < (0 : Int) * 500550077965 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49205735922 rfl
  have hBridge16 : q11EdgeS000G002082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G002082P07LogY) = N3.frac (49205735923) (500550077965) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-49205735923) (500550077965))
  have hInt18 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97748595994706774278084661990336953873667817717732350796676259740468337684520952298357320554204430765366477945810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48928067346119762592208934150133834338085034919122336554279031675956017093600910246618802744835524828152635157572922283400537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-49205735923 : Int) * (98065300253483220778492675911473416930457541591447506255991383303910552042061767057987127418650908022595730998424997316 : Int) * (48928067346119762592208934150133834338085034919122336554279031675956017093600910246618802744835524828152635157572922283400537109375 : Int) = (-4825375267482600322538017088889584279314571047112555148149202443415693876994839698310055219695489245084007656495645546853079782668 : Int) * 500550077965 * 97748595994706774278084661990336953873667817717732350796676259740468337684520952298357320554204430765366477945810546875 := rfl
  have hBridge22 : (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogH0) = N3.frac (-4825375267482600322538017088889584279314571047112555148149202443415693876994839698310055219695489245084007656495645546853079782668) (48928067346119762592208934150133834338085034919122336554279031675956017093600910246618802744835524828152635157572922283400537109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48928067346119762592208934150133834338085034919122336554279031675956017093600910246618802744835524828152635157572922283400537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48928067346119762592208934150133834338085034919122336554279031675956017093600910246618802744835524828152635157572922283400537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4825375267482600322538017088889584279314571047112555148149202443415693876994839698310055219695489245084007656495645546853079782668 : Int) * (48928067346119762592208934150133834338085034919122336554279031675956017093600910246618802744835524828152635157572922283400537109375 : Int) = (-9650750534965200645076034177779168558629142094225110296298404886831387753989679396620110439390978490168015312991291093706159565336 : Int) * 1 * 48928067346119762592208934150133834338085034919122336554279031675956017093600910246618802744835524828152635157572922283400537109375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogH0)) = N3.frac (-9650750534965200645076034177779168558629142094225110296298404886831387753989679396620110439390978490168015312991291093706159565336) (48928067346119762592208934150133834338085034919122336554279031675956017093600910246618802744835524828152635157572922283400537109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (247383312371485028340984570610293351445584428258246798299165037977419080526392003298383930217801797513469643990336629385141663388086181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123827736294786779978910061423844384697608431019655384042858689153999306666964130491158613429023809176284373437023793545327969621476324272353995361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49205735923 : Int) * (201459976154629705231116048133724008475591494690426618196176015112589840558355097191572099923776517303259929680898493154306111921 : Int) * (123827736294786779978910061423844384697608431019655384042858689153999306666964130491158613429023809176284373437023793545327969621476324272353995361328125 : Int) = (9912986385718586289453627947035380551614968878961988811170983608056552807127095783669495690063915739292848206905840911519409833489608238083 : Int) * 500550077965 * 247383312371485028340984570610293351445584428258246798299165037977419080526392003298383930217801797513469643990336629385141663388086181640625 := rfl
  have hBridge32 : ((-q11EdgeS000G002082P07LogY) * q11EdgeS000G002082P07LogP6) = N3.frac (9912986385718586289453627947035380551614968878961988811170983608056552807127095783669495690063915739292848206905840911519409833489608238083) (123827736294786779978910061423844384697608431019655384042858689153999306666964130491158613429023809176284373437023793545327969621476324272353995361328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (500550077965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-49205735923 : Int) * (-49205735923 : Int) * (250550380550767578541225 : Int) = (2421204447724012661929 : Int) * 500550077965 * 500550077965 := rfl
  have hBridge37 : (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) = N3.frac (2421204447724012661929) (250550380550767578541225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G002082P07LogY ^ 2) = (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogY) := pow_two q11EdgeS000G002082P07LogY
  have hBridge39 : (q11EdgeS000G002082P07LogY ^ 2) = N3.frac (2421204447724012661929) (250550380550767578541225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 250550380550767578541225 - (2421204447724012661929 : Int) * 1) * (250550380550767578541225 : Int) = (248129176103043565879296 : Int) * 1 * 250550380550767578541225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G002082P07LogY ^ 2)) = N3.frac (248129176103043565879296) (250550380550767578541225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (123827736294786779978910061423844384697608431019655384042858689153999306666964130491158613429023809176284373437023793545327969621476324272353995361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (250550380550767578541225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (122631121605120464850979293031712537090793208204089184664288954522830171769160373266772513096708218567753732920595524203718827211812248118886400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (248129176103043565879296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9912986385718586289453627947035380551614968878961988811170983608056552807127095783669495690063915739292848206905840911519409833489608238083 : Int) * 250550380550767578541225 * (122631121605120464850979293031712537090793208204089184664288954522830171769160373266772513096708218567753732920595524203718827211812248118886400000000000 : Int) = (9912986385718586289453627947035380551614968878961988811170983608056552807127095783669495690063915739292848206905840911519409833489608238083 : Int) * 123827736294786779978910061423844384697608431019655384042858689153999306666964130491158613429023809176284373437023793545327969621476324272353995361328125 * (248129176103043565879296 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G002082P07LogY) * q11EdgeS000G002082P07LogP6) / ((1 : Rat) - (q11EdgeS000G002082P07LogY ^ 2))) = N3.frac (9912986385718586289453627947035380551614968878961988811170983608056552807127095783669495690063915739292848206905840911519409833489608238083) (122631121605120464850979293031712537090793208204089184664288954522830171769160373266772513096708218567753732920595524203718827211812248118886400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (122631121605120464850979293031712537090793208204089184664288954522830171769160373266772513096708218567753732920595524203718827211812248118886400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (61315560802560232425489646515856268545396604102044592332144477261415085884580186633386256548354109283876866460297762101859413605906124059443200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9912986385718586289453627947035380551614968878961988811170983608056552807127095783669495690063915739292848206905840911519409833489608238083 : Int) * (61315560802560232425489646515856268545396604102044592332144477261415085884580186633386256548354109283876866460297762101859413605906124059443200000000000 : Int) = (9912986385718586289453627947035380551614968878961988811170983608056552807127095783669495690063915739292848206905840911519409833489608238083 : Int) * 1 * 122631121605120464850979293031712537090793208204089184664288954522830171769160373266772513096708218567753732920595524203718827211812248118886400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G002082P07LogY) * q11EdgeS000G002082P07LogP6) / ((1 : Rat) - (q11EdgeS000G002082P07LogY ^ 2)))) = N3.frac (9912986385718586289453627947035380551614968878961988811170983608056552807127095783669495690063915739292848206905840911519409833489608238083) (61315560802560232425489646515856268545396604102044592332144477261415085884580186633386256548354109283876866460297762101859413605906124059443200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G002082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G002082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G002082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G002082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902688684085 : Int) * 274877906944 - (225672171021 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G002082P07LogUp - q11EdgeS000G002082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902688684084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (225672171021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (902688684084 : Int) = (1 : Int) * 1099511627776 * (225672171021 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G002082P07LogUp - q11EdgeS000G002082P07LogDown) / q11EdgeS000G002082P07LogDown) = N3.frac (1) (902688684084) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (48928067346119762592208934150133834338085034919122336554279031675956017093600910246618802744835524828152635157572922283400537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (61315560802560232425489646515856268545396604102044592332144477261415085884580186633386256548354109283876866460297762101859413605906124059443200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (12263112160512046485097929303171253709079320820408918466428895452283017176916037326677251309670821856775373292059552420371882721181224811888640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9650750534965200645076034177779168558629142094225110296298404886831387753989679396620110439390978490168015312991291093706159565336 : Int) * 61315560802560232425489646515856268545396604102044592332144477261415085884580186633386256548354109283876866460297762101859413605906124059443200000000000 - (9912986385718586289453627947035380551614968878961988811170983608056552807127095783669495690063915739292848206905840911519409833489608238083 : Int) * 48928067346119762592208934150133834338085034919122336554279031675956017093600910246618802744835524828152635157572922283400537109375) * (12263112160512046485097929303171253709079320820408918466428895452283017176916037326677251309670821856775373292059552420371882721181224811888640000000000 : Int) = (-2418820988907964590480903904815343178691167254725031163006631245253549369227146495033401836451658848328066543297222936887276925729336084732882915588711 : Int) * 48928067346119762592208934150133834338085034919122336554279031675956017093600910246618802744835524828152635157572922283400537109375 * 61315560802560232425489646515856268545396604102044592332144477261415085884580186633386256548354109283876866460297762101859413605906124059443200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P07LogY) * q11EdgeS000G002082P07LogP6) / ((1 : Rat) - (q11EdgeS000G002082P07LogY ^ 2))))) = N3.frac (-2418820988907964590480903904815343178691167254725031163006631245253549369227146495033401836451658848328066543297222936887276925729336084732882915588711) (12263112160512046485097929303171253709079320820408918466428895452283017176916037326677251309670821856775373292059552420371882721181224811888640000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G002082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12263112160512046485097929303171253709079320820408918466428895452283017176916037326677251309670821856775373292059552420371882721181224811888640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (598784773462502269780172329256408872513638711934029221993598410756006698091603385091662661605020598475360024026345333025970835995176992768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2418820988907964590480903904815343178691167254725031163006631245253549369227146495033401836451658848328066543297222936887276925729336084732882915588711 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 12263112160512046485097929303171253709079320820408918466428895452283017176916037326677251309670821856775373292059552420371882721181224811888640000000000) * (598784773462502269780172329256408872513638711934029221993598410756006698091603385091662661605020598475360024026345333025970835995176992768000000000000000000000 : Int) = (296939483888737300772799367859923031739840001256197574112722873396586989253023637056164552232118800930998250808102786681817974754092836283809337962427301999381 : Int) * 12263112160512046485097929303171253709079320820408918466428895452283017176916037326677251309670821856775373292059552420371882721181224811888640000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P07LogY) * q11EdgeS000G002082P07LogP6) / ((1 : Rat) - (q11EdgeS000G002082P07LogY ^ 2))))) + ((q11EdgeS000G002082P07LogK : Rat) * L2.lo)) = N3.frac (296939483888737300772799367859923031739840001256197574112722873396586989253023637056164552232118800930998250808102786681817974754092836283809337962427301999381) (598784773462502269780172329256408872513638711934029221993598410756006698091603385091662661605020598475360024026345333025970835995176992768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (48928067346119762592208934150133834338085034919122336554279031675956017093600910246618802744835524828152635157572922283400537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (61315560802560232425489646515856268545396604102044592332144477261415085884580186633386256548354109283876866460297762101859413605906124059443200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (20438520267520077475163215505285422848465534700681530777381492420471695294860062211128752182784703094625622153432587367286471201968708019814400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9650750534965200645076034177779168558629142094225110296298404886831387753989679396620110439390978490168015312991291093706159565336 : Int) * 61315560802560232425489646515856268545396604102044592332144477261415085884580186633386256548354109283876866460297762101859413605906124059443200000000000 + (9912986385718586289453627947035380551614968878961988811170983608056552807127095783669495690063915739292848206905840911519409833489608238083 : Int) * 48928067346119762592208934150133834338085034919122336554279031675956017093600910246618802744835524828152635157572922283400537109375) * (20438520267520077475163215505285422848465534700681530777381492420471695294860062211128752182784703094625622153432587367286471201968708019814400000000000 : Int) = (-4031368314839998993211027450499269545853921837507308625758410749548468292973206456517584996896985083420068295002509662674190982274547201332478453822463 : Int) * 48928067346119762592208934150133834338085034919122336554279031675956017093600910246618802744835524828152635157572922283400537109375 * 61315560802560232425489646515856268545396604102044592332144477261415085884580186633386256548354109283876866460297762101859413605906124059443200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P07LogY) * q11EdgeS000G002082P07LogP6) / ((1 : Rat) - (q11EdgeS000G002082P07LogY ^ 2))))) = N3.frac (-4031368314839998993211027450499269545853921837507308625758410749548468292973206456517584996896985083420068295002509662674190982274547201332478453822463) (20438520267520077475163215505285422848465534700681530777381492420471695294860062211128752182784703094625622153432587367286471201968708019814400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (20438520267520077475163215505285422848465534700681530777381492420471695294860062211128752182784703094625622153432587367286471201968708019814400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902688684084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (61315560802560232425489646515856268545396604102044592332144477261415085884580186633386256548354109283876866460297762101859413605906124059443200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4031368314839998993211027450499269545853921837507308625758410749548468292973206456517584996896985083420068295002509662674190982274547201332478453822463 : Int) * 902688684084 + (1 : Int) * 20438520267520077475163215505285422848465534700681530777381492420471695294860062211128752182784703094625622153432587367286471201968708019814400000000000) * (61315560802560232425489646515856268545396604102044592332144477261415085884580186633386256548354109283876866460297762101859413605906124059443200000000000 : Int) = (-12094104944452071501133504204319522881901533634540460977963830732516521236121468529002796887940229091919116040713092919142412782640254145232635361467389 : Int) * 20438520267520077475163215505285422848465534700681530777381492420471695294860062211128752182784703094625622153432587367286471201968708019814400000000000 * 902688684084 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P07LogY) * q11EdgeS000G002082P07LogP6) / ((1 : Rat) - (q11EdgeS000G002082P07LogY ^ 2))))) + ((q11EdgeS000G002082P07LogUp - q11EdgeS000G002082P07LogDown) / q11EdgeS000G002082P07LogDown)) = N3.frac (-12094104944452071501133504204319522881901533634540460977963830732516521236121468529002796887940229091919116040713092919142412782640254145232635361467389) (61315560802560232425489646515856268545396604102044592332144477261415085884580186633386256548354109283876866460297762101859413605906124059443200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G002082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (61315560802560232425489646515856268545396604102044592332144477261415085884580186633386256548354109283876866460297762101859413605906124059443200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (598784773462502269780172329256408872513638711934029221993598410756006698091603385091662661605020598475360024026345333025970835995176992768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12094104944452071501133504204319522881901533634540460977963830732516521236121468529002796887940229091919116040713092919142412782640254145232635361467389 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 61315560802560232425489646515856268545396604102044592332144477261415085884580186633386256548354109283876866460297762101859413605906124059443200000000000) * (598784773462502269780172329256408872513638711934029221993598410756006698091603385091662661605020598475360024026345333025970835995176992768000000000000000000000 : Int) = (296939483889594248539716661615389372013080160295265456003491643883435331072812781816180444616910259293836170069053722956992278586775688242145652709322537585899 : Int) * 61315560802560232425489646515856268545396604102044592332144477261415085884580186633386256548354109283876866460297762101859413605906124059443200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P07LogY) * q11EdgeS000G002082P07LogP6) / ((1 : Rat) - (q11EdgeS000G002082P07LogY ^ 2))))) + ((q11EdgeS000G002082P07LogUp - q11EdgeS000G002082P07LogDown) / q11EdgeS000G002082P07LogDown)) + ((q11EdgeS000G002082P07LogK : Rat) * L2.hi)) = N3.frac (296939483889594248539716661615389372013080160295265456003491643883435331072812781816180444616910259293836170069053722956992278586775688242145652709322537585899) (598784773462502269780172329256408872513638711934029221993598410756006698091603385091662661605020598475360024026345333025970835995176992768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (598784773462502269780172329256408872513638711934029221993598410756006698091603385091662661605020598475360024026345333025970835995176992768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545251699360 : Int) * 598784773462502269780172329256408872513638711934029221993598410756006698091603385091662661605020598475360024026345333025970835995176992768000000000000000000000 ≤ (296939483888737300772799367859923031739840001256197574112722873396586989253023637056164552232118800930998250808102786681817974754092836283809337962427301999381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148882210452999539221407273301290671888734017034104933761372094385822841069763952049010574560912814450580152231645864638175669905449668617353949403342654406656 rfl
  have hInt115 : (296939483888737300772799367859923031739840001256197574112722873396586989253023637056164552232118800930998250808102786681817974754092836283809337962427301999381 : Int) * 1099511627776 < ((545251699360 : Int)+1) * 598784773462502269780172329256408872513638711934029221993598410756006698091603385091662661605020598475360024026345333025970835995176992768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449902563009502730558765055955118200624904694899924288232226316370183857021839433042652087044107784024779871794699468387795166089727324150646050596657345593343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P07LogY) * q11EdgeS000G002082P07LogP6) / ((1 : Rat) - (q11EdgeS000G002082P07LogY ^ 2))))) + ((q11EdgeS000G002082P07LogK : Rat) * L2.lo))) = N3.frac (545251699360) 1099511627776 := root129_rdn_cert (545251699360 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (598784773462502269780172329256408872513638711934029221993598410756006698091603385091662661605020598475360024026345333025970835995176992768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545251699362 : Int)-1) * 598784773462502269780172329256408872513638711934029221993598410756006698091603385091662661605020598475360024026345333025970835995176992768000000000000000000000 < (296939483889594248539716661615389372013080160295265456003491643883435331072812781816180444616910259293836170069053722956992278586775688242145652709322537585899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492321471112739168078790835852673678193742100579759177788541997952632747158135282588646843780740849440246985793445596812922939782663436061207871274750914330623 rfl
  have hInt119 : (296939483889594248539716661615389372013080160295265456003491643883435331072812781816180444616910259293836170069053722956992278586775688242145652709322537585899 : Int) * 1099511627776 ≤ (545251699362 : Int) * 598784773462502269780172329256408872513638711934029221993598410756006698091603385091662661605020598475360024026345333025970835995176992768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106463302349763101701381493403735194319896611354270044205056412803373950933468102503015817824279749035113038232899736213047896212513556706792128725249085669376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P07LogY) * q11EdgeS000G002082P07LogP6) / ((1 : Rat) - (q11EdgeS000G002082P07LogY ^ 2))))) + ((q11EdgeS000G002082P07LogUp - q11EdgeS000G002082P07LogDown) / q11EdgeS000G002082P07LogDown)) + ((q11EdgeS000G002082P07LogK : Rat) * L2.hi))) = N3.frac (545251699362) 1099511627776 := root129_rup_cert (545251699362 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G002082P07LogPositive.lo = N3.frac (17039115605) (34359738368) := rfl
  have hBridge122 : q11EdgeS000G002082P07LogPositive.hi = N3.frac (272625849681) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545251699360 : Int) * 34359738368 = (17039115605 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P07LogY) * q11EdgeS000G002082P07LogP6) / ((1 : Rat) - (q11EdgeS000G002082P07LogY ^ 2))))) + ((q11EdgeS000G002082P07LogK : Rat) * L2.lo))) = q11EdgeS000G002082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545251699362 : Int) * 549755813888 = (272625849681 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G002082P07LogY * q11EdgeS000G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P07LogY) * q11EdgeS000G002082P07LogP6) / ((1 : Rat) - (q11EdgeS000G002082P07LogY ^ 2))))) + ((q11EdgeS000G002082P07LogUp - q11EdgeS000G002082P07LogDown) / q11EdgeS000G002082P07LogDown)) + ((q11EdgeS000G002082P07LogK : Rat) * L2.hi))) = q11EdgeS000G002082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G002082P07LogValue : QI := ⟨((17039115605 : Rat) / 34359738368), ((272625849681 : Rat) / 549755813888)⟩
theorem q11EdgeS000G002082P07LogValue_exact : logI q11EdgeS000G002082P07LogArgument = q11EdgeS000G002082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G002082P07LogArgument q11EdgeS000G002082P07LogK q11EdgeS000G002082P07LogPositive q11EdgeS000G002082P07LogValue q11EdgeS000G002082P07LogK_exact q11EdgeS000G002082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P07LogArgument = N3.frac (40087725226771006370249471098612111754969) (24414242027765606733067133817872906640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24414242027765606733067133817872906640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24414242027765606733067133817872906640624 rfl
  have hInt7 : (0 : Int) * 24414242027765606733067133817872906640625 < (40087725226771006370249471098612111754969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40087725226771006370249471098612111754968 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G002082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082P07LogPositive.lo = N3.frac (17039115605) (34359738368) := rfl
  have hBridge10 : q11EdgeS000G002082P07LogPositive.hi = N3.frac (272625849681) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G002082P07LogValue.lo = N3.frac (17039115605) (34359738368) := rfl
  have hBridge12 : q11EdgeS000G002082P07LogValue.hi = N3.frac (272625849681) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17039115605 : Int) * 34359738368 = (17039115605 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS000G002082P07LogPositive.lo = q11EdgeS000G002082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (272625849681 : Int) * 549755813888 = (272625849681 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G002082P07LogPositive.hi = q11EdgeS000G002082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G002082P07AtanMagnitude : Rat := ((200218017413165313563 : Rat) / 686097596875000000)
def q11EdgeS000G002082P07AtanReduced : Rat := ((686097596875000000 : Rat) / 200218017413165313563)
def q11EdgeS000G002082P07AtanRatio : Rat := ((686097596875000000 : Rat) / 200218017413165313563)
def q11EdgeS000G002082P07AtanDown : Rat := ((3767754247 : Rat) / 1099511627776)
def q11EdgeS000G002082P07AtanUp : Rat := ((470969281 : Rat) / 137438953472)
def q11EdgeS000G002082P07AtanIndex : Nat := 0
theorem q11EdgeS000G002082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G002082P07AtanArgument = q11EdgeS000G002082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G002082P07AtanArgument = N3.frac (200218017413165313563) (686097596875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (686097596875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 686097596874999999 rfl
  have hInt5 : (0 : Int) * 686097596875000000 ≤ (200218017413165313563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200218017413165313563 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G002082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G002082P07AtanMagnitude = N3.frac (200218017413165313563) (686097596875000000) := rfl
  have hInt8 : (686097596875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (686097596875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200218017413165313563 : Int) * 686097596875000000 = (200218017413165313563 : Int) * 686097596875000000 := rfl
  have hBridge11 : q11EdgeS000G002082P07AtanArgument = q11EdgeS000G002082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G002082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G002082P07AtanMagnitude = q11EdgeS000G002082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G002082P07AtanMagnitude = N3.frac (200218017413165313563) (686097596875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (686097596875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 686097596874999999 rfl
  have hInt5 : (1 : Int) * 686097596875000000 < (200218017413165313563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199531919816290313562 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G002082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (686097596875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200218017413165313563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200218017413165313563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 686097596875000000 * (200218017413165313563 : Int) = (686097596875000000 : Int) * 1 * (200218017413165313563 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G002082P07AtanMagnitude) = N3.frac (686097596875000000) (200218017413165313563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G002082P07AtanReduced = N3.frac (686097596875000000) (200218017413165313563) := rfl
  have hInt14 : (200218017413165313563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (200218017413165313563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (686097596875000000 : Int) * 200218017413165313563 = (686097596875000000 : Int) * 200218017413165313563 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G002082P07AtanMagnitude) = q11EdgeS000G002082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G002082P07AtanIndex_exact : atIdx q11EdgeS000G002082P07AtanReduced = q11EdgeS000G002082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G002082P07AtanReduced = N3.frac (686097596875000000) (200218017413165313563) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (200218017413165313563 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200218017413165313562 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (686097596875000000 : Int) * 8 < (1 : Int) * 200218017413165313563 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194729236638165313562 rfl
  have hBridge13 : q11EdgeS000G002082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G002082P07AtanIndex]
theorem q11EdgeS000G002082P07AtanRatio_exact : (q11EdgeS000G002082P07AtanReduced - (q11EdgeS000G002082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G002082P07AtanReduced * ((q11EdgeS000G002082P07AtanIndex : Rat) / 4)) = q11EdgeS000G002082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G002082P07AtanReduced = N3.frac (686097596875000000) (200218017413165313563) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G002082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G002082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G002082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G002082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (200218017413165313563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200218017413165313563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((686097596875000000 : Int) * 1 - (0 : Int) * 200218017413165313563) * (200218017413165313563 : Int) = (686097596875000000 : Int) * 200218017413165313563 * 1 := rfl
  have hBridge16 : (q11EdgeS000G002082P07AtanReduced - ((q11EdgeS000G002082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (686097596875000000) (200218017413165313563) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (200218017413165313563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (686097596875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 200218017413165313563 * 1 := rfl
  have hBridge22 : (q11EdgeS000G002082P07AtanReduced * ((q11EdgeS000G002082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G002082P07AtanReduced * ((q11EdgeS000G002082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (200218017413165313563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (200218017413165313563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (686097596875000000 : Int) * 1 * (200218017413165313563 : Int) = (686097596875000000 : Int) * 200218017413165313563 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082P07AtanReduced - ((q11EdgeS000G002082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082P07AtanReduced * ((q11EdgeS000G002082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (686097596875000000) (200218017413165313563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G002082P07AtanRatio = N3.frac (686097596875000000) (200218017413165313563) := rfl
  have hInt35 : (200218017413165313563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (200218017413165313563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (686097596875000000 : Int) * 200218017413165313563 = (686097596875000000 : Int) * 200218017413165313563 := rfl
  have hBridge38 : ((q11EdgeS000G002082P07AtanReduced - ((q11EdgeS000G002082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082P07AtanReduced * ((q11EdgeS000G002082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G002082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G002082P07AtanDown_exact : rdn q11EdgeS000G002082P07AtanRatio = q11EdgeS000G002082P07AtanDown := by
  have hBridge1 : q11EdgeS000G002082P07AtanRatio = N3.frac (686097596875000000) (200218017413165313563) := rfl
  have hInt2 : 0 < (200218017413165313563 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3767754247 : Int) * 200218017413165313563 ≤ (686097596875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118859536909920047939 rfl
  have hInt4 : (686097596875000000 : Int) * 1099511627776 < ((3767754247 : Int)+1) * 200218017413165313563 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81358480503245265623 rfl
  have hBridge5 : (rdn q11EdgeS000G002082P07AtanRatio) = N3.frac (3767754247) 1099511627776 := root129_rdn_cert (3767754247 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082P07AtanDown = N3.frac (3767754247) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3767754247 : Int) * 1099511627776 = (3767754247 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G002082P07AtanRatio) = q11EdgeS000G002082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G002082P07AtanUp_exact : rup q11EdgeS000G002082P07AtanRatio = q11EdgeS000G002082P07AtanUp := by
  have hBridge1 : q11EdgeS000G002082P07AtanRatio = N3.frac (686097596875000000) (200218017413165313563) := rfl
  have hInt2 : 0 < (200218017413165313563 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3767754248 : Int)-1) * 200218017413165313563 < (686097596875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118859536909920047938 rfl
  have hInt4 : (686097596875000000 : Int) * 1099511627776 ≤ (3767754248 : Int) * 200218017413165313563 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81358480503245265624 rfl
  have hBridge5 : (rup q11EdgeS000G002082P07AtanRatio) = N3.frac (3767754248) 1099511627776 := root129_rup_cert (3767754248 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082P07AtanUp = N3.frac (470969281) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3767754248 : Int) * 137438953472 = (470969281 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G002082P07AtanRatio) = q11EdgeS000G002082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G002082P07AtanH0 : Rat := ((8947460805431688695710485510336826971468048119428320097844164620876224090908729003384571372479630060561184018852488408857973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G002082P07AtanH1 : Rat := ((2467047644731119932566121454127575836364009549536944130617328863306939767355846575217772002821328763 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G002082P07AtanH2 : Rat := ((1224414746004190070693751248740925192289682254540446291174573991994561470613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G002082P07AtanH3 : Rat := ((144687340643913809126929039359401140442030886913759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G002082P07AtanH4 : Rat := ((13298056252012328842934855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G002082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082P07AtanP1 : Rat := ((14195972065786537009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G002082P07AtanP2 : Rat := ((201525622892591679041323947636526666081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G002082P07AtanP3 : Rat := ((2860852113123463331788881728755106250487565330353091491729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G002082P07AtanP4 : Rat := ((40612576682247071418374249995702797212418160623290677829602080046192875898561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G002082P07AtanP5 : Rat := ((576535004100793101874738535606740749504086420279306368557870583879325807557694856144827356344049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G002082P07AtanP6 : Rat := ((8184474813162985436267727921528688646110339294984245071908127720356307667576130591239101651994757912671410475409441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G002082P07AtanH6_exact : hsum (-q11EdgeS000G002082P07AtanDown ^ 2) 6 0 = q11EdgeS000G002082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G002082P07AtanDown = N3.frac (3767754247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3767754247 : Int) * (3767754247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14195972065786537009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P07AtanDown ^ 2) = (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) := pow_two q11EdgeS000G002082P07AtanDown
  have hBridge8 : (q11EdgeS000G002082P07AtanDown ^ 2) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P07AtanDown ^ 2)) = N3.frac (-14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G002082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G002082P07AtanH5_exact : hsum (-q11EdgeS000G002082P07AtanDown ^ 2) 5 1 = q11EdgeS000G002082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G002082P07AtanDown = N3.frac (3767754247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3767754247 : Int) * (3767754247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14195972065786537009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P07AtanDown ^ 2) = (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) := pow_two q11EdgeS000G002082P07AtanDown
  have hBridge8 : (q11EdgeS000G002082P07AtanDown ^ 2) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P07AtanDown ^ 2)) = N3.frac (-14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14195972065786537009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P07AtanDown ^ 2)) * q11EdgeS000G002082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082P07AtanDown ^ 2)) * q11EdgeS000G002082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082P07AtanDown ^ 2)) * q11EdgeS000G002082P07AtanH6)) = q11EdgeS000G002082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P07AtanDown ^ 2) 5 0 q11EdgeS000G002082P07AtanH6 q11EdgeS000G002082P07AtanH5 q11EdgeS000G002082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6963be0b1f0e40e5 : q11EdgeS000G002082P07AtanH4 = N3.frac (13298056252012328842934855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G002082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P07AtanH4_exact : hsum (-q11EdgeS000G002082P07AtanDown ^ 2) 4 2 = q11EdgeS000G002082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G002082P07AtanDown = N3.frac (3767754247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3767754247 : Int) * (3767754247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14195972065786537009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P07AtanDown ^ 2) = (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) := pow_two q11EdgeS000G002082P07AtanDown
  have hBridge8 : (q11EdgeS000G002082P07AtanDown ^ 2) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P07AtanDown ^ 2)) = N3.frac (-14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P07AtanH4 = N3.frac (13298056252012328842934855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6963be0b1f0e40e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14195972065786537009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14195972065786537009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P07AtanDown ^ 2)) * q11EdgeS000G002082P07AtanH5) = N3.frac (-14195972065786537009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14195972065786537009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298056252012328842934855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082P07AtanDown ^ 2)) * q11EdgeS000G002082P07AtanH5)) = N3.frac (13298056252012328842934855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298056252012328842934855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298056252012328842934855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082P07AtanDown ^ 2)) * q11EdgeS000G002082P07AtanH5)) = q11EdgeS000G002082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P07AtanDown ^ 2) 4 1 q11EdgeS000G002082P07AtanH5 q11EdgeS000G002082P07AtanH4 q11EdgeS000G002082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_961a7eeb08c77c67 : q11EdgeS000G002082P07AtanH3 = N3.frac (144687340643913809126929039359401140442030886913759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G002082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P07AtanH3_exact : hsum (-q11EdgeS000G002082P07AtanDown ^ 2) 3 3 = q11EdgeS000G002082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G002082P07AtanDown = N3.frac (3767754247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3767754247 : Int) * (3767754247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14195972065786537009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P07AtanDown ^ 2) = (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) := pow_two q11EdgeS000G002082P07AtanDown
  have hBridge8 : (q11EdgeS000G002082P07AtanDown ^ 2) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P07AtanDown ^ 2)) = N3.frac (-14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P07AtanH3 = N3.frac (144687340643913809126929039359401140442030886913759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_961a7eeb08c77c67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P07AtanH4 = N3.frac (13298056252012328842934855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6963be0b1f0e40e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14195972065786537009 : Int) * (13298056252012328842934855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-188778835082825033679868501554071986633548695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P07AtanDown ^ 2)) * q11EdgeS000G002082P07AtanH4) = N3.frac (-188778835082825033679868501554071986633548695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-188778835082825033679868501554071986633548695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144687340643913809126929039359401140442030886913759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082P07AtanDown ^ 2)) * q11EdgeS000G002082P07AtanH4)) = N3.frac (144687340643913809126929039359401140442030886913759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144687340643913809126929039359401140442030886913759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144687340643913809126929039359401140442030886913759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082P07AtanDown ^ 2)) * q11EdgeS000G002082P07AtanH4)) = q11EdgeS000G002082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P07AtanDown ^ 2) 3 2 q11EdgeS000G002082P07AtanH4 q11EdgeS000G002082P07AtanH3 q11EdgeS000G002082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cbc4a905464fe846 : q11EdgeS000G002082P07AtanH2 = N3.frac (1224414746004190070693751248740925192289682254540446291174573991994561470613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G002082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P07AtanH2_exact : hsum (-q11EdgeS000G002082P07AtanDown ^ 2) 2 4 = q11EdgeS000G002082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G002082P07AtanDown = N3.frac (3767754247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3767754247 : Int) * (3767754247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14195972065786537009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P07AtanDown ^ 2) = (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) := pow_two q11EdgeS000G002082P07AtanDown
  have hBridge8 : (q11EdgeS000G002082P07AtanDown ^ 2) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P07AtanDown ^ 2)) = N3.frac (-14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P07AtanH2 = N3.frac (1224414746004190070693751248740925192289682254540446291174573991994561470613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cbc4a905464fe846
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P07AtanH3 = N3.frac (144687340643913809126929039359401140442030886913759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_961a7eeb08c77c67
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14195972065786537009 : Int) * (144687340643913809126929039359401140442030886913759 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2053977446053941494783854783467835752817198871529360739821100244806831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P07AtanDown ^ 2)) * q11EdgeS000G002082P07AtanH3) = N3.frac (-2053977446053941494783854783467835752817198871529360739821100244806831) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2053977446053941494783854783467835752817198871529360739821100244806831 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224414746004190070693751248740925192289682254540446291174573991994561470613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082P07AtanDown ^ 2)) * q11EdgeS000G002082P07AtanH3)) = N3.frac (1224414746004190070693751248740925192289682254540446291174573991994561470613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224414746004190070693751248740925192289682254540446291174573991994561470613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224414746004190070693751248740925192289682254540446291174573991994561470613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082P07AtanDown ^ 2)) * q11EdgeS000G002082P07AtanH3)) = q11EdgeS000G002082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P07AtanDown ^ 2) 2 3 q11EdgeS000G002082P07AtanH3 q11EdgeS000G002082P07AtanH2 q11EdgeS000G002082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_99bfefcadc6d2b5d : q11EdgeS000G002082P07AtanH1 = N3.frac (2467047644731119932566121454127575836364009549536944130617328863306939767355846575217772002821328763) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G002082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P07AtanH1_exact : hsum (-q11EdgeS000G002082P07AtanDown ^ 2) 1 5 = q11EdgeS000G002082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G002082P07AtanDown = N3.frac (3767754247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3767754247 : Int) * (3767754247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14195972065786537009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P07AtanDown ^ 2) = (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) := pow_two q11EdgeS000G002082P07AtanDown
  have hBridge8 : (q11EdgeS000G002082P07AtanDown ^ 2) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P07AtanDown ^ 2)) = N3.frac (-14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P07AtanH1 = N3.frac (2467047644731119932566121454127575836364009549536944130617328863306939767355846575217772002821328763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_99bfefcadc6d2b5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P07AtanH2 = N3.frac (1224414746004190070693751248740925192289682254540446291174573991994561470613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cbc4a905464fe846
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14195972065786537009 : Int) * (1224414746004190070693751248740925192289682254540446291174573991994561470613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17381757531212600128616498256856002114173784989818671504193727724015920793260058749207590416517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P07AtanDown ^ 2)) * q11EdgeS000G002082P07AtanH2) = N3.frac (-17381757531212600128616498256856002114173784989818671504193727724015920793260058749207590416517) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17381757531212600128616498256856002114173784989818671504193727724015920793260058749207590416517 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467047644731119932566121454127575836364009549536944130617328863306939767355846575217772002821328763 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082P07AtanDown ^ 2)) * q11EdgeS000G002082P07AtanH2)) = N3.frac (2467047644731119932566121454127575836364009549536944130617328863306939767355846575217772002821328763) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467047644731119932566121454127575836364009549536944130617328863306939767355846575217772002821328763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467047644731119932566121454127575836364009549536944130617328863306939767355846575217772002821328763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082P07AtanDown ^ 2)) * q11EdgeS000G002082P07AtanH2)) = q11EdgeS000G002082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P07AtanDown ^ 2) 1 4 q11EdgeS000G002082P07AtanH2 q11EdgeS000G002082P07AtanH1 q11EdgeS000G002082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0e36010472b5b536 : q11EdgeS000G002082P07AtanH0 = N3.frac (8947460805431688695710485510336826971468048119428320097844164620876224090908729003384571372479630060561184018852488408857973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G002082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P07AtanH0_exact : hsum (-q11EdgeS000G002082P07AtanDown ^ 2) 0 6 = q11EdgeS000G002082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G002082P07AtanDown = N3.frac (3767754247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3767754247 : Int) * (3767754247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14195972065786537009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P07AtanDown ^ 2) = (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) := pow_two q11EdgeS000G002082P07AtanDown
  have hBridge8 : (q11EdgeS000G002082P07AtanDown ^ 2) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P07AtanDown ^ 2)) = N3.frac (-14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P07AtanH0 = N3.frac (8947460805431688695710485510336826971468048119428320097844164620876224090908729003384571372479630060561184018852488408857973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e36010472b5b536
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P07AtanH1 = N3.frac (2467047644731119932566121454127575836364009549536944130617328863306939767355846575217772002821328763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_99bfefcadc6d2b5d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14195972065786537009 : Int) * (2467047644731119932566121454127575836364009549536944130617328863306939767355846575217772002821328763 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-35022139449567447274420653609173084382452724939374114070049537119919379625736007149776636047525364220472033081655689867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P07AtanDown ^ 2)) * q11EdgeS000G002082P07AtanH1) = N3.frac (-35022139449567447274420653609173084382452724939374114070049537119919379625736007149776636047525364220472033081655689867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-35022139449567447274420653609173084382452724939374114070049537119919379625736007149776636047525364220472033081655689867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947460805431688695710485510336826971468048119428320097844164620876224090908729003384571372479630060561184018852488408857973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082P07AtanDown ^ 2)) * q11EdgeS000G002082P07AtanH1)) = N3.frac (8947460805431688695710485510336826971468048119428320097844164620876224090908729003384571372479630060561184018852488408857973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947460805431688695710485510336826971468048119428320097844164620876224090908729003384571372479630060561184018852488408857973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947460805431688695710485510336826971468048119428320097844164620876224090908729003384571372479630060561184018852488408857973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082P07AtanDown ^ 2)) * q11EdgeS000G002082P07AtanH1)) = q11EdgeS000G002082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P07AtanDown ^ 2) 0 5 q11EdgeS000G002082P07AtanH1 q11EdgeS000G002082P07AtanH0 q11EdgeS000G002082P07AtanH1_exact hBridge33
theorem q11EdgeS000G002082P07AtanP0_exact : (q11EdgeS000G002082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G002082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G002082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7b8b7700f2b10c11 : q11EdgeS000G002082P07AtanP1 = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G002082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P07AtanP1_exact : (q11EdgeS000G002082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G002082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G002082P07AtanP1 = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7b8b7700f2b10c11
  have hBridge2 : q11EdgeS000G002082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082P07AtanDown = N3.frac (3767754247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3767754247 : Int) * (3767754247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14195972065786537009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P07AtanDown ^ 2) = (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) := pow_two q11EdgeS000G002082P07AtanDown
  have hBridge10 : (q11EdgeS000G002082P07AtanDown ^ 2) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14195972065786537009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14195972065786537009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P07AtanP0 * (q11EdgeS000G002082P07AtanDown ^ 2)) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14195972065786537009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14195972065786537009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P07AtanP0 * (q11EdgeS000G002082P07AtanDown ^ 2)) = q11EdgeS000G002082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P07AtanDown ^ 2) 0 q11EdgeS000G002082P07AtanP0 q11EdgeS000G002082P07AtanP1 q11EdgeS000G002082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6d1350a1bc88c4b1 : q11EdgeS000G002082P07AtanP2 = N3.frac (201525622892591679041323947636526666081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G002082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P07AtanP2_exact : (q11EdgeS000G002082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G002082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G002082P07AtanP2 = N3.frac (201525622892591679041323947636526666081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d1350a1bc88c4b1
  have hBridge2 : q11EdgeS000G002082P07AtanP1 = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7b8b7700f2b10c11
  have hBridge3 : q11EdgeS000G002082P07AtanDown = N3.frac (3767754247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3767754247 : Int) * (3767754247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14195972065786537009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P07AtanDown ^ 2) = (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) := pow_two q11EdgeS000G002082P07AtanDown
  have hBridge10 : (q11EdgeS000G002082P07AtanDown ^ 2) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14195972065786537009 : Int) * (14195972065786537009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (201525622892591679041323947636526666081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P07AtanP1 * (q11EdgeS000G002082P07AtanDown ^ 2)) = N3.frac (201525622892591679041323947636526666081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (201525622892591679041323947636526666081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (201525622892591679041323947636526666081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P07AtanP1 * (q11EdgeS000G002082P07AtanDown ^ 2)) = q11EdgeS000G002082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P07AtanDown ^ 2) 1 q11EdgeS000G002082P07AtanP1 q11EdgeS000G002082P07AtanP2 q11EdgeS000G002082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f6b76b3323dd3a81 : q11EdgeS000G002082P07AtanP3 = N3.frac (2860852113123463331788881728755106250487565330353091491729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G002082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P07AtanP3_exact : (q11EdgeS000G002082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G002082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G002082P07AtanP3 = N3.frac (2860852113123463331788881728755106250487565330353091491729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f6b76b3323dd3a81
  have hBridge2 : q11EdgeS000G002082P07AtanP2 = N3.frac (201525622892591679041323947636526666081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d1350a1bc88c4b1
  have hBridge3 : q11EdgeS000G002082P07AtanDown = N3.frac (3767754247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3767754247 : Int) * (3767754247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14195972065786537009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P07AtanDown ^ 2) = (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) := pow_two q11EdgeS000G002082P07AtanDown
  have hBridge10 : (q11EdgeS000G002082P07AtanDown ^ 2) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (201525622892591679041323947636526666081 : Int) * (14195972065786537009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2860852113123463331788881728755106250487565330353091491729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P07AtanP2 * (q11EdgeS000G002082P07AtanDown ^ 2)) = N3.frac (2860852113123463331788881728755106250487565330353091491729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2860852113123463331788881728755106250487565330353091491729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2860852113123463331788881728755106250487565330353091491729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P07AtanP2 * (q11EdgeS000G002082P07AtanDown ^ 2)) = q11EdgeS000G002082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P07AtanDown ^ 2) 2 q11EdgeS000G002082P07AtanP2 q11EdgeS000G002082P07AtanP3 q11EdgeS000G002082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_52b328ce1da1ccaa : q11EdgeS000G002082P07AtanP4 = N3.frac (40612576682247071418374249995702797212418160623290677829602080046192875898561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G002082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P07AtanP4_exact : (q11EdgeS000G002082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G002082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G002082P07AtanP4 = N3.frac (40612576682247071418374249995702797212418160623290677829602080046192875898561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_52b328ce1da1ccaa
  have hBridge2 : q11EdgeS000G002082P07AtanP3 = N3.frac (2860852113123463331788881728755106250487565330353091491729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f6b76b3323dd3a81
  have hBridge3 : q11EdgeS000G002082P07AtanDown = N3.frac (3767754247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3767754247 : Int) * (3767754247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14195972065786537009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P07AtanDown ^ 2) = (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) := pow_two q11EdgeS000G002082P07AtanDown
  have hBridge10 : (q11EdgeS000G002082P07AtanDown ^ 2) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2860852113123463331788881728755106250487565330353091491729 : Int) * (14195972065786537009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (40612576682247071418374249995702797212418160623290677829602080046192875898561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P07AtanP3 * (q11EdgeS000G002082P07AtanDown ^ 2)) = N3.frac (40612576682247071418374249995702797212418160623290677829602080046192875898561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40612576682247071418374249995702797212418160623290677829602080046192875898561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (40612576682247071418374249995702797212418160623290677829602080046192875898561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P07AtanP3 * (q11EdgeS000G002082P07AtanDown ^ 2)) = q11EdgeS000G002082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P07AtanDown ^ 2) 3 q11EdgeS000G002082P07AtanP3 q11EdgeS000G002082P07AtanP4 q11EdgeS000G002082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_073532203285ceb0 : q11EdgeS000G002082P07AtanP5 = N3.frac (576535004100793101874738535606740749504086420279306368557870583879325807557694856144827356344049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G002082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P07AtanP5_exact : (q11EdgeS000G002082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G002082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G002082P07AtanP5 = N3.frac (576535004100793101874738535606740749504086420279306368557870583879325807557694856144827356344049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_073532203285ceb0
  have hBridge2 : q11EdgeS000G002082P07AtanP4 = N3.frac (40612576682247071418374249995702797212418160623290677829602080046192875898561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_52b328ce1da1ccaa
  have hBridge3 : q11EdgeS000G002082P07AtanDown = N3.frac (3767754247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3767754247 : Int) * (3767754247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14195972065786537009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P07AtanDown ^ 2) = (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) := pow_two q11EdgeS000G002082P07AtanDown
  have hBridge10 : (q11EdgeS000G002082P07AtanDown ^ 2) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40612576682247071418374249995702797212418160623290677829602080046192875898561 : Int) * (14195972065786537009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (576535004100793101874738535606740749504086420279306368557870583879325807557694856144827356344049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P07AtanP4 * (q11EdgeS000G002082P07AtanDown ^ 2)) = N3.frac (576535004100793101874738535606740749504086420279306368557870583879325807557694856144827356344049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (576535004100793101874738535606740749504086420279306368557870583879325807557694856144827356344049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (576535004100793101874738535606740749504086420279306368557870583879325807557694856144827356344049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P07AtanP4 * (q11EdgeS000G002082P07AtanDown ^ 2)) = q11EdgeS000G002082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P07AtanDown ^ 2) 4 q11EdgeS000G002082P07AtanP4 q11EdgeS000G002082P07AtanP5 q11EdgeS000G002082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f6fb338ca7319dfd : q11EdgeS000G002082P07AtanP6 = N3.frac (8184474813162985436267727921528688646110339294984245071908127720356307667576130591239101651994757912671410475409441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G002082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P07AtanP6_exact : (q11EdgeS000G002082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G002082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G002082P07AtanP6 = N3.frac (8184474813162985436267727921528688646110339294984245071908127720356307667576130591239101651994757912671410475409441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f6fb338ca7319dfd
  have hBridge2 : q11EdgeS000G002082P07AtanP5 = N3.frac (576535004100793101874738535606740749504086420279306368557870583879325807557694856144827356344049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_073532203285ceb0
  have hBridge3 : q11EdgeS000G002082P07AtanDown = N3.frac (3767754247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3767754247 : Int) * (3767754247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14195972065786537009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P07AtanDown ^ 2) = (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanDown) := pow_two q11EdgeS000G002082P07AtanDown
  have hBridge10 : (q11EdgeS000G002082P07AtanDown ^ 2) = N3.frac (14195972065786537009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (576535004100793101874738535606740749504086420279306368557870583879325807557694856144827356344049 : Int) * (14195972065786537009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8184474813162985436267727921528688646110339294984245071908127720356307667576130591239101651994757912671410475409441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P07AtanP5 * (q11EdgeS000G002082P07AtanDown ^ 2)) = N3.frac (8184474813162985436267727921528688646110339294984245071908127720356307667576130591239101651994757912671410475409441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8184474813162985436267727921528688646110339294984245071908127720356307667576130591239101651994757912671410475409441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8184474813162985436267727921528688646110339294984245071908127720356307667576130591239101651994757912671410475409441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P07AtanP5 * (q11EdgeS000G002082P07AtanDown ^ 2)) = q11EdgeS000G002082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P07AtanDown ^ 2) 5 q11EdgeS000G002082P07AtanP5 q11EdgeS000G002082P07AtanP6 q11EdgeS000G002082P07AtanP5_exact hBridge19
def q11EdgeS000G002082P07AtanSeries : QI := ⟨((529816376487924255136524290843792151980024667359621860734587442947386573503669573981115415888360895170836653460459565431858082889743991143363428210918569106273 : Rat) / (45045 * 2 ^ 520)), ((529816376628543418585508160906589900227933586035340693447289353219531848522595808931164408980162566565846147308854576025677296216539572822041004200554516358303 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G002082P07AtanShifted : QI := ⟨((529816376487924255136524290843792151980024667359621860734587442947386573503669573981115415888360895170836653460459565431858082889743991143363428210918569106273 : Rat) / (45045 * 2 ^ 520)), ((529816376628543418585508160906589900227933586035340693447289353219531848522595808931164408980162566565846147308854576025677296216539572822041004200554516358303 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G002082P07AtanPositive : QI := ⟨((4622169150276058137318570086639772236318672863711919737438013135080549816172431590879937200416057743609601788476302976364466243783617035749701527478445566565393170012103030557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4622169150278740235024831643199606831708540803134761233455325303068555134917746384490463876113998001894450216084456950166388088155286208414427460093024844325009516233281718499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G002082P07AtanValue : QI := ⟨((861670543339 : Rat) / 549755813888), ((215417635835 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_aff5dd671d8734b0 : q11EdgeS000G002082P07AtanSeries.lo = N3.frac (529816376487924255136524290843792151980024667359621860734587442947386573503669573981115415888360895170836653460459565431858082889743991143363428210918569106273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c27cba2c8728d88 : q11EdgeS000G002082P07AtanSeries.hi = N3.frac (529816376628543418585508160906589900227933586035340693447289353219531848522595808931164408980162566565846147308854576025677296216539572822041004200554516358303) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P07AtanSeries_exact : atser q11EdgeS000G002082P07AtanRatio = q11EdgeS000G002082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G002082P07AtanRatio q11EdgeS000G002082P07AtanDown q11EdgeS000G002082P07AtanUp q11EdgeS000G002082P07AtanH0 q11EdgeS000G002082P07AtanP6 q11EdgeS000G002082P07AtanSeries
    q11EdgeS000G002082P07AtanDown_exact q11EdgeS000G002082P07AtanUp_exact q11EdgeS000G002082P07AtanH0_exact q11EdgeS000G002082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P07AtanDown = N3.frac (3767754247) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G002082P07AtanUp = N3.frac (470969281) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G002082P07AtanH0 = N3.frac (8947460805431688695710485510336826971468048119428320097844164620876224090908729003384571372479630060561184018852488408857973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e36010472b5b536
  have hBridge7 : q11EdgeS000G002082P07AtanP6 = N3.frac (8184474813162985436267727921528688646110339294984245071908127720356307667576130591239101651994757912671410475409441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f6fb338ca7319dfd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (3767754247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3767754247 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G002082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3767754247 : Int) * (8947460805431688695710485510336826971468048119428320097844164620876224090908729003384571372479630060561184018852488408857973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (33711833449531285751645072464003542222252886126776416260727806794473538179845077791874296162934745081668268290379991268992900190561331 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanH0) = N3.frac (33711833449531285751645072464003542222252886126776416260727806794473538179845077791874296162934745081668268290379991268992900190561331) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3767754247 : Int) * (8184474813162985436267727921528688646110339294984245071908127720356307667576130591239101651994757912671410475409441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (30837089736759369880696879705380199378722910909287875167770668612190906567748630230967746241767965147204561934204210391645927 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanP6) = N3.frac (30837089736759369880696879705380199378722910909287875167770668612190906567748630230967746241767965147204561934204210391645927) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (30837089736759369880696879705380199378722910909287875167770668612190906567748630230967746241767965147204561934204210391645927 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (30837089736759369880696879705380199378722910909287875167770668612190906567748630230967746241767965147204561934204210391645927 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanP6) / (13 : Rat)) = N3.frac (30837089736759369880696879705380199378722910909287875167770668612190906567748630230967746241767965147204561934204210391645927) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((33711833449531285751645072464003542222252886126776416260727806794473538179845077791874296162934745081668268290379991268992900190561331 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (30837089736759369880696879705380199378722910909287875167770668612190906567748630230967746241767965147204561934204210391645927 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (529816376487924255136524290843792151980024667359621860734587442947386573503669573981115415888360895170836653460459565431858082889743991143363428210918569106273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanH0) - ((q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanP6) / (13 : Rat))) = N3.frac (529816376487924255136524290843792151980024667359621860734587442947386573503669573981115415888360895170836653460459565431858082889743991143363428210918569106273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((33711833449531285751645072464003542222252886126776416260727806794473538179845077791874296162934745081668268290379991268992900190561331 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (30837089736759369880696879705380199378722910909287875167770668612190906567748630230967746241767965147204561934204210391645927 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (529816376487924255136524290844005853011900409792895090110945727729081123276270938956028066621843378153351151467960171913313534888214118757567463388932675380383 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanH0) + ((q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanP6) / (13 : Rat))) = N3.frac (529816376487924255136524290844005853011900409792895090110945727729081123276270938956028066621843378153351151467960171913313534888214118757567463388932675380383) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((470969281 : Int) * 1099511627776 - (3767754247 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G002082P07AtanUp - q11EdgeS000G002082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((529816376487924255136524290844005853011900409792895090110945727729081123276270938956028066621843378153351151467960171913313534888214118757567463388932675380383 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (529816376628543418585508160906589900227933586035340693447289353219531848522595808931164408980162566565846147308854576025677296216539572822041004200554516358303 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanH0) + ((q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G002082P07AtanUp - q11EdgeS000G002082P07AtanDown)) = N3.frac (529816376628543418585508160906589900227933586035340693447289353219531848522595808931164408980162566565846147308854576025677296216539572822041004200554516358303) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G002082P07AtanSeries.lo = N3.frac (529816376487924255136524290843792151980024667359621860734587442947386573503669573981115415888360895170836653460459565431858082889743991143363428210918569106273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aff5dd671d8734b0
  have hBridge52 : q11EdgeS000G002082P07AtanSeries.hi = N3.frac (529816376628543418585508160906589900227933586035340693447289353219531848522595808931164408980162566565846147308854576025677296216539572822041004200554516358303) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c27cba2c8728d88
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (529816376487924255136524290843792151980024667359621860734587442947386573503669573981115415888360895170836653460459565431858082889743991143363428210918569106273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (529816376487924255136524290843792151980024667359621860734587442947386573503669573981115415888360895170836653460459565431858082889743991143363428210918569106273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanH0) - ((q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanP6) / (13 : Rat))) = q11EdgeS000G002082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (529816376628543418585508160906589900227933586035340693447289353219531848522595808931164408980162566565846147308854576025677296216539572822041004200554516358303 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (529816376628543418585508160906589900227933586035340693447289353219531848522595808931164408980162566565846147308854576025677296216539572822041004200554516358303 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanH0) + ((q11EdgeS000G002082P07AtanDown * q11EdgeS000G002082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G002082P07AtanUp - q11EdgeS000G002082P07AtanDown)) = q11EdgeS000G002082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b251680f65759c35 : q11EdgeS000G002082P07AtanShifted.lo = N3.frac (529816376487924255136524290843792151980024667359621860734587442947386573503669573981115415888360895170836653460459565431858082889743991143363428210918569106273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f8e534a29e80a8b : q11EdgeS000G002082P07AtanShifted.hi = N3.frac (529816376628543418585508160906589900227933586035340693447289353219531848522595808931164408980162566565846147308854576025677296216539572822041004200554516358303) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P07AtanShifted_exact : atanS q11EdgeS000G002082P07AtanReduced = q11EdgeS000G002082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G002082P07AtanReduced q11EdgeS000G002082P07AtanRatio q11EdgeS000G002082P07AtanIndex q11EdgeS000G002082P07AtanSeries q11EdgeS000G002082P07AtanShifted
    q11EdgeS000G002082P07AtanIndex_exact q11EdgeS000G002082P07AtanRatio_exact q11EdgeS000G002082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P07AtanSeries.lo = N3.frac (529816376487924255136524290843792151980024667359621860734587442947386573503669573981115415888360895170836653460459565431858082889743991143363428210918569106273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aff5dd671d8734b0
  have hBridge5 : q11EdgeS000G002082P07AtanSeries.hi = N3.frac (529816376628543418585508160906589900227933586035340693447289353219531848522595808931164408980162566565846147308854576025677296216539572822041004200554516358303) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c27cba2c8728d88
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (529816376487924255136524290843792151980024667359621860734587442947386573503669573981115415888360895170836653460459565431858082889743991143363428210918569106273 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (529816376487924255136524290843792151980024667359621860734587442947386573503669573981115415888360895170836653460459565431858082889743991143363428210918569106273 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G002082P07AtanSeries.lo) = N3.frac (529816376487924255136524290843792151980024667359621860734587442947386573503669573981115415888360895170836653460459565431858082889743991143363428210918569106273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (529816376628543418585508160906589900227933586035340693447289353219531848522595808931164408980162566565846147308854576025677296216539572822041004200554516358303 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (529816376628543418585508160906589900227933586035340693447289353219531848522595808931164408980162566565846147308854576025677296216539572822041004200554516358303 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G002082P07AtanSeries.hi) = N3.frac (529816376628543418585508160906589900227933586035340693447289353219531848522595808931164408980162566565846147308854576025677296216539572822041004200554516358303) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G002082P07AtanShifted.lo = N3.frac (529816376487924255136524290843792151980024667359621860734587442947386573503669573981115415888360895170836653460459565431858082889743991143363428210918569106273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b251680f65759c35
  have hBridge17 : q11EdgeS000G002082P07AtanShifted.hi = N3.frac (529816376628543418585508160906589900227933586035340693447289353219531848522595808931164408980162566565846147308854576025677296216539572822041004200554516358303) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f8e534a29e80a8b
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (529816376487924255136524290843792151980024667359621860734587442947386573503669573981115415888360895170836653460459565431858082889743991143363428210918569106273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (529816376487924255136524290843792151980024667359621860734587442947386573503669573981115415888360895170836653460459565431858082889743991143363428210918569106273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G002082P07AtanSeries.lo) = q11EdgeS000G002082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (529816376628543418585508160906589900227933586035340693447289353219531848522595808931164408980162566565846147308854576025677296216539572822041004200554516358303 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (529816376628543418585508160906589900227933586035340693447289353219531848522595808931164408980162566565846147308854576025677296216539572822041004200554516358303 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G002082P07AtanSeries.hi) = q11EdgeS000G002082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G002082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4443a55c4f54e0a9 : q11EdgeS000G002082P07AtanPositive.lo = N3.frac (4622169150276058137318570086639772236318672863711919737438013135080549816172431590879937200416057743609601788476302976364466243783617035749701527478445566565393170012103030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_46e856fda6cee4c5 : q11EdgeS000G002082P07AtanPositive.hi = N3.frac (4622169150278740235024831643199606831708540803134761233455325303068555134917746384490463876113998001894450216084456950166388088155286208414427460093024844325009516233281718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P07AtanPositive_exact : atanP q11EdgeS000G002082P07AtanMagnitude = q11EdgeS000G002082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G002082P07AtanMagnitude q11EdgeS000G002082P07AtanReduced q11EdgeS000G002082P07AtanShifted q11EdgeS000G002082P07AtanPositive
    q11EdgeS000G002082P07AtanReduced_exact q11EdgeS000G002082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P07AtanMagnitude = N3.frac (200218017413165313563) (686097596875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (686097596875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 686097596874999999 rfl
  have hInt7 : (1 : Int) * 686097596875000000 < (200218017413165313563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199531919816290313562 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G002082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G002082P07AtanShifted.lo = N3.frac (529816376487924255136524290843792151980024667359621860734587442947386573503669573981115415888360895170836653460459565431858082889743991143363428210918569106273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b251680f65759c35
  have hBridge24 : q11EdgeS000G002082P07AtanShifted.hi = N3.frac (529816376628543418585508160906589900227933586035340693447289353219531848522595808931164408980162566565846147308854576025677296216539572822041004200554516358303) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f8e534a29e80a8b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (529816376628543418585508160906589900227933586035340693447289353219531848522595808931164408980162566565846147308854576025677296216539572822041004200554516358303 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4622169150276058137318570086639772236318672863711919737438013135080549816172431590879937200416057743609601788476302976364466243783617035749701527478445566565393170012103030557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082P07AtanShifted.hi) = N3.frac (4622169150276058137318570086639772236318672863711919737438013135080549816172431590879937200416057743609601788476302976364466243783617035749701527478445566565393170012103030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (529816376487924255136524290843792151980024667359621860734587442947386573503669573981115415888360895170836653460459565431858082889743991143363428210918569106273 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4622169150278740235024831643199606831708540803134761233455325303068555134917746384490463876113998001894450216084456950166388088155286208414427460093024844325009516233281718499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082P07AtanShifted.lo) = N3.frac (4622169150278740235024831643199606831708540803134761233455325303068555134917746384490463876113998001894450216084456950166388088155286208414427460093024844325009516233281718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G002082P07AtanPositive.lo = N3.frac (4622169150276058137318570086639772236318672863711919737438013135080549816172431590879937200416057743609601788476302976364466243783617035749701527478445566565393170012103030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4443a55c4f54e0a9
  have hBridge46 : q11EdgeS000G002082P07AtanPositive.hi = N3.frac (4622169150278740235024831643199606831708540803134761233455325303068555134917746384490463876113998001894450216084456950166388088155286208414427460093024844325009516233281718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46e856fda6cee4c5
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4622169150276058137318570086639772236318672863711919737438013135080549816172431590879937200416057743609601788476302976364466243783617035749701527478445566565393170012103030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4622169150276058137318570086639772236318672863711919737438013135080549816172431590879937200416057743609601788476302976364466243783617035749701527478445566565393170012103030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082P07AtanShifted.hi) = q11EdgeS000G002082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4622169150278740235024831643199606831708540803134761233455325303068555134917746384490463876113998001894450216084456950166388088155286208414427460093024844325009516233281718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4622169150278740235024831643199606831708540803134761233455325303068555134917746384490463876113998001894450216084456950166388088155286208414427460093024844325009516233281718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082P07AtanShifted.lo) = q11EdgeS000G002082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G002082P07AtanValue_exact : atanI q11EdgeS000G002082P07AtanArgument = q11EdgeS000G002082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G002082P07AtanArgument q11EdgeS000G002082P07AtanMagnitude q11EdgeS000G002082P07AtanPositive q11EdgeS000G002082P07AtanValue
    q11EdgeS000G002082P07AtanMagnitude_exact q11EdgeS000G002082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P07AtanArgument = N3.frac (200218017413165313563) (686097596875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (686097596875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 686097596874999999 rfl
  have hInt7 : (0 : Int) * 686097596875000000 ≤ (200218017413165313563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200218017413165313563 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G002082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082P07AtanPositive.lo = N3.frac (4622169150276058137318570086639772236318672863711919737438013135080549816172431590879937200416057743609601788476302976364466243783617035749701527478445566565393170012103030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4443a55c4f54e0a9
  have hBridge10 : q11EdgeS000G002082P07AtanPositive.hi = N3.frac (4622169150278740235024831643199606831708540803134761233455325303068555134917746384490463876113998001894450216084456950166388088155286208414427460093024844325009516233281718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46e856fda6cee4c5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1723341086678 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4622169150276058137318570086639772236318672863711919737438013135080549816172431590879937200416057743609601788476302976364466243783617035749701527478445566565393170012103030557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1472951931115742123700593431115716257838145654142837687507632591945855106915134725009050330202897870302101361047781823005791829574254253820900355739231074240112748749737951232 rfl
  have hInt13 : (4622169150276058137318570086639772236318672863711919737438013135080549816172431590879937200416057743609601788476302976364466243783617035749701527478445566565393170012103030557 : Int) * 1099511627776 < ((1723341086678 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1476045667537892086994289166756267818393827165137359381337864601571951830265836581485287695973509184875132452682737044966411996847933896780843314766037764159887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G002082P07AtanPositive.lo) = N3.frac (1723341086678) 1099511627776 := root129_rdn_cert (1723341086678 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1723341086680 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4622169150278740235024831643199606831708540803134761233455325303068555134917746384490463876113998001894450216084456950166388088155286208414427460093024844325009516233281718499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1472951947328027873720937551675775594089588076096563519485422255434842865977832783827066581202055332000341572711209457259703977904079769194906004108165506745878453218101428223 rfl
  have hInt17 : (4622169150278740235024831643199606831708540803134761233455325303068555134917746384490463876113998001894450216084456950166388088155286208414427460093024844325009516233281718499 : Int) * 1099511627776 ≤ (1723341086680 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1476045651325606336973945046196208482142384743183633549360074938082964071203138522667271444974351723176892241019309410712499848518108381406837666397103331654121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G002082P07AtanPositive.hi) = N3.frac (1723341086680) 1099511627776 := root129_rup_cert (1723341086680 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G002082P07AtanValue.lo = N3.frac (861670543339) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G002082P07AtanValue.hi = N3.frac (215417635835) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723341086678 : Int) * 549755813888 = (861670543339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G002082P07AtanPositive.lo) = q11EdgeS000G002082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723341086680 : Int) * 137438953472 = (215417635835 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G002082P07AtanPositive.hi) = q11EdgeS000G002082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G002082P07 : EV := ⟨⟨((-525998229057 : Rat) / 549755813888), ((-8218722329 : Rat) / 8589934592)⟩, ⟨((17039115605 : Rat) / 68719476736), ((272625849681 : Rat) / 1099511627776)⟩, ⟨((861670543339 : Rat) / 549755813888), ((215417635835 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G002082P07AtU_exact : edge q11EdgeS000G002082P07U q11EdgeS000G002082Y = q11EdgeS000G002082P07 := by
  refine q11Edge082_exact q11EdgeS000G002082P07U q11EdgeS000G002082Y q11EdgeS000G002082P07LogArgument q11EdgeS000G002082P07AtanArgument q11EdgeS000G002082P07LogValue q11EdgeS000G002082P07AtanValue q11EdgeS000G002082P07
    q11EdgeS000G002082P07LogArgument_exact q11EdgeS000G002082P07AtanArgument_exact q11EdgeS000G002082P07LogValue_exact q11EdgeS000G002082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P07U = N3.frac (200218017413165313563) (156250574487793825625) := rfl
  have hBridge5 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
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
  have hInt17 : 0 < (156250574487793825625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156250574487793825624 rfl
  have hInt18 : (0 : Int) * 156250574487793825625 ≤ (200218017413165313563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200218017413165313563 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G002082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000919180470121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000919180470120 rfl
  have hInt22 : (0 : Int) * 250000919180470121 ≤ (1097756155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097756155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G002082P07LogValue.lo = N3.frac (17039115605) (34359738368) := rfl
  have hBridge25 : q11EdgeS000G002082P07LogValue.hi = N3.frac (272625849681) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (17039115605 : Int) * (68719476736 : Int) = (17039115605 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P07LogValue.lo) = N3.frac (17039115605) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (272625849681 : Int) * (1099511627776 : Int) = (272625849681 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P07LogValue.hi) = N3.frac (272625849681) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G002082P07AtanValue.lo = N3.frac (861670543339) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G002082P07AtanValue.hi = N3.frac (215417635835) (137438953472) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((17039115605 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-51680361131 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P07LogValue.lo) - (1 : Rat)) = N3.frac (-51680361131) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156250574487793825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10737457718500582916001628160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (200218017413165313563 : Int) * (-51680361131 : Int) * (10737457718500582916001628160000 : Int) = (-10347339444845229838738692319753 : Int) * 156250574487793825625 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS000G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P07LogValue.lo) - (1 : Rat))) = N3.frac (-10347339444845229838738692319753) (10737457718500582916001628160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147491543700116583200325632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1097756155000000 : Int) * (861670543339 : Int) * (2147491543700116583200325632 : Int) = (14779752227071585961640625 : Int) * 250000919180470121 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G002082Y * q11EdgeS000G002082P07AtanValue.lo) = N3.frac (14779752227071585961640625) (2147491543700116583200325632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10737457718500582916001628160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147491543700116583200325632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10737457718500582916001628160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10347339444845229838738692319753 : Int) * 2147491543700116583200325632 + (14779752227071585961640625 : Int) * 10737457718500582916001628160000) * (10737457718500582916001628160000 : Int) = (-10273440683709871908930489194753 : Int) * 10737457718500582916001628160000 * 2147491543700116583200325632 := rfl
  have hBridge57 : ((q11EdgeS000G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P07AtanValue.lo)) = N3.frac (-10273440683709871908930489194753) (10737457718500582916001628160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((272625849681 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-826885778095 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P07LogValue.hi) - (1 : Rat)) = N3.frac (-826885778095) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156250574487793825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34359864699201865331205210112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (200218017413165313563 : Int) * (-826885778095 : Int) * (34359864699201865331205210112000 : Int) = (-33111486223464691880481182360497 : Int) * 156250574487793825625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P07LogValue.hi) - (1 : Rat))) = N3.frac (-33111486223464691880481182360497) (34359864699201865331205210112000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (536872885925029145800081408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1097756155000000 : Int) * (215417635835 : Int) * (536872885925029145800081408 : Int) = (3694938056772184600390625 : Int) * 250000919180470121 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G002082Y * q11EdgeS000G002082P07AtanValue.hi) = N3.frac (3694938056772184600390625) (536872885925029145800081408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34359864699201865331205210112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (536872885925029145800081408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34359864699201865331205210112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-33111486223464691880481182360497 : Int) * 536872885925029145800081408 + (3694938056772184600390625 : Int) * 34359864699201865331205210112000) * (34359864699201865331205210112000 : Int) = (-32875010187831272066056182360497 : Int) * 34359864699201865331205210112000 * 536872885925029145800081408 := rfl
  have hBridge77 : ((q11EdgeS000G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P07AtanValue.hi)) = N3.frac (-32875010187831272066056182360497) (34359864699201865331205210112000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10737457718500582916001628160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1051996458114 : Int) * 10737457718500582916001628160000 ≤ (-10273440683709871908930489194753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5420849369472193218392381980672 rfl
  have hInt80 : (-10273440683709871908930489194753 : Int) * 1099511627776 < ((-1051996458114 : Int)+1) * 10737457718500582916001628160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5316608349028389697609246179327 rfl
  have hBridge81 : (rdn ((q11EdgeS000G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P07AtanValue.lo))) = N3.frac (-1051996458114) 1099511627776 := root129_rdn_cert (-1051996458114 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34359864699201865331205210112000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1051996458112 : Int)-1) * 34359864699201865331205210112000 < (-32875010187831272066056182360497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27317009844537027537617528291327 rfl
  have hInt84 : (-32875010187831272066056182360497 : Int) * 1099511627776 ≤ (-1051996458112 : Int) * 34359864699201865331205210112000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7042854854664837793587681820672 rfl
  have hBridge85 : (rup ((q11EdgeS000G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P07AtanValue.hi))) = N3.frac (-1051996458112) 1099511627776 := root129_rup_cert (-1051996458112 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G002082P07.g.lo = N3.frac (-525998229057) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1051996458114 : Int) * 549755813888 = (-525998229057 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P07AtanValue.lo))) = q11EdgeS000G002082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G002082P07.g.hi = N3.frac (-8218722329) (8589934592) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1051996458112 : Int) * 8589934592 = (-8218722329 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P07AtanValue.hi))) = q11EdgeS000G002082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G002082P07.l.lo = N3.frac (17039115605) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (17039115605 : Int) * 68719476736 = (17039115605 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P07LogValue.lo) = q11EdgeS000G002082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G002082P07.l.hi = N3.frac (272625849681) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (272625849681 : Int) * 1099511627776 = (272625849681 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P07LogValue.hi) = q11EdgeS000G002082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G002082P07.a.lo = N3.frac (861670543339) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (861670543339 : Int) * 549755813888 = (861670543339 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G002082P07AtanValue.lo = q11EdgeS000G002082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G002082P07.a.hi = N3.frac (215417635835) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (215417635835 : Int) * 137438953472 = (215417635835 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G002082P07AtanValue.hi = q11EdgeS000G002082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G002082P07_exact : edge (q11EdgeS000G002082X - pinnedEdge 7) q11EdgeS000G002082Y = q11EdgeS000G002082P07 := by
  rw [q11EdgeS000G002082P07U_exact]
  exact q11EdgeS000G002082P07AtU_exact

end Li2Lean.P0.Q11Data
end
