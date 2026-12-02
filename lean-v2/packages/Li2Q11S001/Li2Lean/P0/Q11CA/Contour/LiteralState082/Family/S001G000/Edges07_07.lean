/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G000.Coordinates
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
def q11EdgeS001G000082P07U : Rat := ((200026366570139918227 : Rat) / 156400865299451130625)
def q11EdgeS001G000082P07LogArgument : Rat := ((40134164935260062313802863144890246823529 : Rat) / 24461230666417056799626960882590812890625)
def q11EdgeS001G000082P07AtanArgument : Rat := ((200026366570139918227 : Rat) / 11118345740625000000)
theorem q11EdgeS001G000082P07U_exact : q11EdgeS001G000082X - pinnedEdge 7 = q11EdgeS001G000082P07U := by
  have hBridge1 : q11EdgeS001G000082X = N3.frac (3007818720256179521441) (1251206922395609045000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156400865299451130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007818720256179521441 : Int) * 32 - (36 : Int) * 1251206922395609045000) * (156400865299451130625 : Int) = (200026366570139918227 : Int) * 1251206922395609045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G000082X - pinnedEdge 7) = N3.frac (200026366570139918227) (156400865299451130625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G000082P07U = N3.frac (200026366570139918227) (156400865299451130625) := rfl
  have hInt9 : (156400865299451130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156400865299451130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200026366570139918227 : Int) * 156400865299451130625 = (200026366570139918227 : Int) * 156400865299451130625 := rfl
  have hBridge12 : (q11EdgeS001G000082X - pinnedEdge 7) = q11EdgeS001G000082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G000082P07LogArgument_exact : q11EdgeS001G000082P07U ^ 2 + q11EdgeS001G000082Y ^ 2 = q11EdgeS001G000082P07LogArgument := by
  have hBridge1 : q11EdgeS001G000082P07U = N3.frac (200026366570139918227) (156400865299451130625) := rfl
  have hInt2 : (156400865299451130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156400865299451130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24461230666417056799626960882590812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200026366570139918227 : Int) * (200026366570139918227 : Int) * (24461230666417056799626960882590812890625 : Int) = (40010547323251988234027472519890246823529 : Int) * 156400865299451130625 * 156400865299451130625 := rfl
  have hBridge6 : (q11EdgeS001G000082P07U * q11EdgeS001G000082P07U) = N3.frac (40010547323251988234027472519890246823529) (24461230666417056799626960882590812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P07U ^ 2) = (q11EdgeS001G000082P07U * q11EdgeS001G000082P07U) := pow_two q11EdgeS001G000082P07U
  have hBridge8 : (q11EdgeS001G000082P07U ^ 2) = N3.frac (40010547323251988234027472519890246823529) (24461230666417056799626960882590812890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt10 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17789353185000000 : Int) * (17789353185000000 : Int) * (62620750506027665407045019859432481 : Int) = (316461086740669644225000000000000 : Int) * 250241384479121809 * 250241384479121809 := rfl
  have hBridge14 : (q11EdgeS001G000082Y * q11EdgeS001G000082Y) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G000082Y ^ 2) = (q11EdgeS001G000082Y * q11EdgeS001G000082Y) := pow_two q11EdgeS001G000082Y
  have hBridge16 : (q11EdgeS001G000082Y ^ 2) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := hBridge15.trans hBridge14
  have hInt17 : (24461230666417056799626960882590812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24461230666417056799626960882590812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((40010547323251988234027472519890246823529 : Int) * 62620750506027665407045019859432481 + (316461086740669644225000000000000 : Int) * 24461230666417056799626960882590812890625) * (24461230666417056799626960882590812890625 : Int) = (40134164935260062313802863144890246823529 : Int) * 24461230666417056799626960882590812890625 * 62620750506027665407045019859432481 := rfl
  have hBridge21 : ((q11EdgeS001G000082P07U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = N3.frac (40134164935260062313802863144890246823529) (24461230666417056799626960882590812890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G000082P07LogArgument = N3.frac (40134164935260062313802863144890246823529) (24461230666417056799626960882590812890625) := rfl
  have hInt23 : (24461230666417056799626960882590812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24461230666417056799626960882590812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40134164935260062313802863144890246823529 : Int) * 24461230666417056799626960882590812890625 = (40134164935260062313802863144890246823529 : Int) * 24461230666417056799626960882590812890625 := rfl
  have hBridge26 : ((q11EdgeS001G000082P07U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = q11EdgeS001G000082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G000082P07AtanArgument_exact : q11EdgeS001G000082P07U / q11EdgeS001G000082Y = q11EdgeS001G000082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G000082P07U = N3.frac (200026366570139918227) (156400865299451130625) := rfl
  have hBridge2 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt3 : (156400865299451130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11118345740625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17789353185000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (200026366570139918227 : Int) * 250241384479121809 * (11118345740625000000 : Int) = (200026366570139918227 : Int) * 156400865299451130625 * (17789353185000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G000082P07U / q11EdgeS001G000082Y) = N3.frac (200026366570139918227) (11118345740625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G000082P07AtanArgument = N3.frac (200026366570139918227) (11118345740625000000) := rfl
  have hInt10 : (11118345740625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11118345740625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200026366570139918227 : Int) * 11118345740625000000 = (200026366570139918227 : Int) * 11118345740625000000 := rfl
  have hBridge13 : (q11EdgeS001G000082P07U / q11EdgeS001G000082Y) = q11EdgeS001G000082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G000082P07LogK : Int := 1
def q11EdgeS001G000082P07LogDown : Rat := ((901998383057 : Rat) / 1099511627776)
def q11EdgeS001G000082P07LogUp : Rat := ((450999191529 : Rat) / 549755813888)
def q11EdgeS001G000082P07LogY : Rat := ((-197513244719 : Rat) / 2001510010833)
theorem q11EdgeS001G000082P07LogK_exact : logRed q11EdgeS001G000082P07LogArgument = q11EdgeS001G000082P07LogK := by
  have hBridge1 : q11EdgeS001G000082P07LogArgument = N3.frac (40134164935260062313802863144890246823529) (24461230666417056799626960882590812890625) := rfl
  have hInt2 : (24461230666417056799626960882590812890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11751414998875320838873507873157541493306 : Int) * 40134164935260062313802863144890246823529 + (19280846259099246016183154795964931099595 : Int) * 24461230666417056799626960882590812890625 = 1 := rfl
  have hBridge4 : q11EdgeS001G000082P07LogArgument.num = (40134164935260062313802863144890246823529 : Int) ∧ q11EdgeS001G000082P07LogArgument.den = (24461230666417056799626960882590812890625 : Nat) := N3.canonical hInt2 (-11751414998875320838873507873157541493306) (19280846259099246016183154795964931099595) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40134164935260062313802863144890246823529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40134164935260062313802863144890246823529 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40134164935260062313802863144890246823529 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24461230666417056799626960882590812890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24461230666417056799626960882590812890625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24461230666417056799626960882590812890625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24461230666417056799626960882590812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24461230666417056799626960882590812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40134164935260062313802863144890246823529 : Int) * 1 * (24461230666417056799626960882590812890625 : Int) = (40134164935260062313802863144890246823529 : Int) * 24461230666417056799626960882590812890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G000082P07LogArgument / pow2z (0 : Int)) = N3.frac (40134164935260062313802863144890246823529) (24461230666417056799626960882590812890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24461230666417056799626960882590812890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24461230666417056799626960882590812890624 rfl
  have hInt41 : (4 : Int) * 24461230666417056799626960882590812890625 < (40134164935260062313802863144890246823529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22557572140111959742900745904307488908086 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G000082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G000082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G000082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40134164935260062313802863144890246823529 : Int) - (Nat.log2 24461230666417056799626960882590812890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G000082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G000082P07LogDown_exact : rdn (q11EdgeS001G000082P07LogArgument / pow2z q11EdgeS001G000082P07LogK) = q11EdgeS001G000082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G000082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G000082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P07LogArgument = N3.frac (40134164935260062313802863144890246823529) (24461230666417056799626960882590812890625) := rfl
  have hInt10 : (24461230666417056799626960882590812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48922461332834113599253921765181625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40134164935260062313802863144890246823529 : Int) * 1 * (48922461332834113599253921765181625781250 : Int) = (40134164935260062313802863144890246823529 : Int) * 24461230666417056799626960882590812890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P07LogArgument / pow2z q11EdgeS001G000082P07LogK) = N3.frac (40134164935260062313802863144890246823529) (48922461332834113599253921765181625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48922461332834113599253921765181625781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901998383057 : Int) * 48922461332834113599253921765181625781250 ≤ (40134164935260062313802863144890246823529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13277202795687055447828125190819818460254 rfl
  have hInt18 : (40134164935260062313802863144890246823529 : Int) * 1099511627776 < ((901998383057 : Int)+1) * 48922461332834113599253921765181625781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35645258537147058151425796574361807320995 rfl
  have hBridge19 : (rdn (q11EdgeS001G000082P07LogArgument / pow2z q11EdgeS001G000082P07LogK)) = N3.frac (901998383057) 1099511627776 := root129_rdn_cert (901998383057 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082P07LogDown = N3.frac (901998383057) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901998383057 : Int) * 1099511627776 = (901998383057 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G000082P07LogArgument / pow2z q11EdgeS001G000082P07LogK)) = q11EdgeS001G000082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082P07LogUp_exact : rup (q11EdgeS001G000082P07LogArgument / pow2z q11EdgeS001G000082P07LogK) = q11EdgeS001G000082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G000082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G000082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P07LogArgument = N3.frac (40134164935260062313802863144890246823529) (24461230666417056799626960882590812890625) := rfl
  have hInt10 : (24461230666417056799626960882590812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48922461332834113599253921765181625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40134164935260062313802863144890246823529 : Int) * 1 * (48922461332834113599253921765181625781250 : Int) = (40134164935260062313802863144890246823529 : Int) * 24461230666417056799626960882590812890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P07LogArgument / pow2z q11EdgeS001G000082P07LogK) = N3.frac (40134164935260062313802863144890246823529) (48922461332834113599253921765181625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48922461332834113599253921765181625781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901998383058 : Int)-1) * 48922461332834113599253921765181625781250 < (40134164935260062313802863144890246823529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13277202795687055447828125190819818460253 rfl
  have hInt18 : (40134164935260062313802863144890246823529 : Int) * 1099511627776 ≤ (901998383058 : Int) * 48922461332834113599253921765181625781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35645258537147058151425796574361807320996 rfl
  have hBridge19 : (rup (q11EdgeS001G000082P07LogArgument / pow2z q11EdgeS001G000082P07LogK)) = N3.frac (901998383058) 1099511627776 := root129_rup_cert (901998383058 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082P07LogUp = N3.frac (450999191529) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901998383058 : Int) * 549755813888 = (450999191529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G000082P07LogArgument / pow2z q11EdgeS001G000082P07LogK)) = q11EdgeS001G000082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082P07LogY_exact : logCoordinate q11EdgeS001G000082P07LogDown = q11EdgeS001G000082P07LogY := by
  have hBridge1 : q11EdgeS001G000082P07LogDown = N3.frac (901998383057) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((901998383057 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-197513244719 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G000082P07LogDown - (1 : Rat)) = N3.frac (-197513244719) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((901998383057 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2001510010833 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G000082P07LogDown + (1 : Rat)) = N3.frac (2001510010833) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-197513244719 : Int) * 1099511627776 * (2001510010833 : Int) = (-197513244719 : Int) * 1099511627776 * (2001510010833 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G000082P07LogDown - (1 : Rat)) / (q11EdgeS001G000082P07LogDown + (1 : Rat))) = N3.frac (-197513244719) (2001510010833) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G000082P07LogDown = ((q11EdgeS001G000082P07LogDown - (1 : Rat)) / (q11EdgeS001G000082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G000082P07LogDown = N3.frac (-197513244719) (2001510010833) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G000082P07LogY = N3.frac (-197513244719) (2001510010833) := rfl
  have hInt23 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-197513244719 : Int) * 2001510010833 = (-197513244719 : Int) * 2001510010833 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G000082P07LogDown = q11EdgeS001G000082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G000082P07LogH0 : Rat := ((2108590858737441079465908633387855096788731000110110406359289141494730213052200046639587902884326099286526453599992799483772 : Rat) / 2101728394636137444234281159123982199995761104710067711906089530076856062334777444743386835519767050669820070442203019791285)
def q11EdgeS001G000082P07LogH1 : Rat := ((175908829342851968921501651808208502630929394963418827022599669211982177294700415455536636414776167 : Rat) / 524639588135556787077718980525067310615944206334048584634573253178608510760039261046168868073596565)
def q11EdgeS001G000082P07LogH2 : Rat := ((26375994514511491635426699401624698109277641174087972246986585117899648992 : Rat) / 130962068239411520498798234585336346154871151366309861371899629189846644085)
def q11EdgeS001G000082P07LogH3 : Rat := ((6588142802130320858532030119277026271456924745045 : Rat) / 45767588240706464536127396946806077651484564580471)
def q11EdgeS001G000082P07LogH4 : Rat := ((548365048082305207202388 : Rat) / 4896273950901319283432531)
def q11EdgeS001G000082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082P07LogP1 : Rat := ((39011481839427581388961 : Rat) / 4006042323464715777353889)
def q11EdgeS001G000082P07LogP2 : Rat := ((1521895715307987989101475719002743817972659521 : Rat) / 16048375097390578473707009319009923332338743424321)
def q11EdgeS001G000082P07LogP3 : Rat := ((59371407059240222012267534074253321964315938045480745032112320947681 : Rat) / 64290469862983837335773678796437842657845837943461204673477999784106534369)
def q11EdgeS001G000082P07LogP4 : Rat := ((2316166568272812426864861795284410505896926653833991778512155561008408287403929857791949441 : Rat) / 257550343266546059110880226803214861575099883109442032456972324287680541645837455422664717054311041)
def q11EdgeS001G000082P07LogP5 : Rat := ((90357090015264125306419193606235415127691768846101318568049747349593658579153577493808443867422202949546667520801 : Rat) / 1031757575548649290805919841751773079997919087766760513117534860219547521509799836510389901073340188510638943671626936988449)
def q11EdgeS001G000082P07LogP6 : Rat := ((3524963976193999667230793420880471282944037015640114452968529154420271646258900717365819343303326957918114441346476961336871957939277761 : Rat) / 4133264515203233028214304078133773363097137052399803518916086218144421459196175715514188869909564287943493735510541859289241706140752502163778228161)
theorem q11EdgeS001G000082P07LogH6_exact : hsum (q11EdgeS001G000082P07LogY ^ 2) 6 0 = q11EdgeS001G000082P07LogH6 := by
  have hBridge1 : q11EdgeS001G000082P07LogY = N3.frac (-197513244719) (2001510010833) := rfl
  have hInt2 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197513244719 : Int) * (-197513244719 : Int) * (4006042323464715777353889 : Int) = (39011481839427581388961 : Int) * 2001510010833 * 2001510010833 := rfl
  have hBridge6 : (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) = N3.frac (39011481839427581388961) (4006042323464715777353889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P07LogY ^ 2) = (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) := pow_two q11EdgeS001G000082P07LogY
  have hBridge8 : (q11EdgeS001G000082P07LogY ^ 2) = N3.frac (39011481839427581388961) (4006042323464715777353889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G000082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G000082P07LogH5_exact : hsum (q11EdgeS001G000082P07LogY ^ 2) 5 1 = q11EdgeS001G000082P07LogH5 := by
  have hBridge1 : q11EdgeS001G000082P07LogY = N3.frac (-197513244719) (2001510010833) := rfl
  have hInt2 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197513244719 : Int) * (-197513244719 : Int) * (4006042323464715777353889 : Int) = (39011481839427581388961 : Int) * 2001510010833 * 2001510010833 := rfl
  have hBridge6 : (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) = N3.frac (39011481839427581388961) (4006042323464715777353889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P07LogY ^ 2) = (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) := pow_two q11EdgeS001G000082P07LogY
  have hBridge8 : (q11EdgeS001G000082P07LogY ^ 2) = N3.frac (39011481839427581388961) (4006042323464715777353889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39011481839427581388961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4006042323464715777353889 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G000082P07LogY ^ 2) * q11EdgeS001G000082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082P07LogY ^ 2) * q11EdgeS001G000082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082P07LogY ^ 2) * q11EdgeS001G000082P07LogH6)) = q11EdgeS001G000082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P07LogY ^ 2) 5 0 q11EdgeS001G000082P07LogH6 q11EdgeS001G000082P07LogH5 q11EdgeS001G000082P07LogH6_exact hBridge32
theorem q11EdgeS001G000082P07LogH4_exact : hsum (q11EdgeS001G000082P07LogY ^ 2) 4 2 = q11EdgeS001G000082P07LogH4 := by
  have hBridge1 : q11EdgeS001G000082P07LogY = N3.frac (-197513244719) (2001510010833) := rfl
  have hInt2 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197513244719 : Int) * (-197513244719 : Int) * (4006042323464715777353889 : Int) = (39011481839427581388961 : Int) * 2001510010833 * 2001510010833 := rfl
  have hBridge6 : (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) = N3.frac (39011481839427581388961) (4006042323464715777353889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P07LogY ^ 2) = (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) := pow_two q11EdgeS001G000082P07LogY
  have hBridge8 : (q11EdgeS001G000082P07LogY ^ 2) = N3.frac (39011481839427581388961) (4006042323464715777353889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P07LogH4 = N3.frac (548365048082305207202388) (4896273950901319283432531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44066465558111873550892779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39011481839427581388961 : Int) * (1 : Int) * (44066465558111873550892779 : Int) = (39011481839427581388961 : Int) * 4006042323464715777353889 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G000082P07LogY ^ 2) * q11EdgeS001G000082P07LogH5) = N3.frac (39011481839427581388961) (44066465558111873550892779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44066465558111873550892779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4896273950901319283432531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44066465558111873550892779 + (39011481839427581388961 : Int) * 9) * (4896273950901319283432531 : Int) = (548365048082305207202388 : Int) * 9 * 44066465558111873550892779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082P07LogY ^ 2) * q11EdgeS001G000082P07LogH5)) = N3.frac (548365048082305207202388) (4896273950901319283432531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4896273950901319283432531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4896273950901319283432531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (548365048082305207202388 : Int) * 4896273950901319283432531 = (548365048082305207202388 : Int) * 4896273950901319283432531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082P07LogY ^ 2) * q11EdgeS001G000082P07LogH5)) = q11EdgeS001G000082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P07LogY ^ 2) 4 1 q11EdgeS001G000082P07LogH5 q11EdgeS001G000082P07LogH4 q11EdgeS001G000082P07LogH5_exact hBridge32
theorem q11EdgeS001G000082P07LogH3_exact : hsum (q11EdgeS001G000082P07LogY ^ 2) 3 3 = q11EdgeS001G000082P07LogH3 := by
  have hBridge1 : q11EdgeS001G000082P07LogY = N3.frac (-197513244719) (2001510010833) := rfl
  have hInt2 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197513244719 : Int) * (-197513244719 : Int) * (4006042323464715777353889 : Int) = (39011481839427581388961 : Int) * 2001510010833 * 2001510010833 := rfl
  have hBridge6 : (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) = N3.frac (39011481839427581388961) (4006042323464715777353889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P07LogY ^ 2) = (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) := pow_two q11EdgeS001G000082P07LogY
  have hBridge8 : (q11EdgeS001G000082P07LogY ^ 2) = N3.frac (39011481839427581388961) (4006042323464715777353889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P07LogH3 = N3.frac (6588142802130320858532030119277026271456924745045) (45767588240706464536127396946806077651484564580471) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P07LogH4 = N3.frac (548365048082305207202388) (4896273950901319283432531) := rfl
  have hInt19 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4896273950901319283432531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6538226891529494933732485278115153950212080654353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39011481839427581388961 : Int) * (548365048082305207202388 : Int) * (6538226891529494933732485278115153950212080654353 : Int) = (7130844371546560685649263023124617320692012956 : Int) * 4006042323464715777353889 * 4896273950901319283432531 := rfl
  have hBridge23 : ((q11EdgeS001G000082P07LogY ^ 2) * q11EdgeS001G000082P07LogH4) = N3.frac (7130844371546560685649263023124617320692012956) (6538226891529494933732485278115153950212080654353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6538226891529494933732485278115153950212080654353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45767588240706464536127396946806077651484564580471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6538226891529494933732485278115153950212080654353 + (7130844371546560685649263023124617320692012956 : Int) * 7) * (45767588240706464536127396946806077651484564580471 : Int) = (6588142802130320858532030119277026271456924745045 : Int) * 7 * 6538226891529494933732485278115153950212080654353 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082P07LogY ^ 2) * q11EdgeS001G000082P07LogH4)) = N3.frac (6588142802130320858532030119277026271456924745045) (45767588240706464536127396946806077651484564580471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45767588240706464536127396946806077651484564580471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45767588240706464536127396946806077651484564580471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6588142802130320858532030119277026271456924745045 : Int) * 45767588240706464536127396946806077651484564580471 = (6588142802130320858532030119277026271456924745045 : Int) * 45767588240706464536127396946806077651484564580471 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082P07LogY ^ 2) * q11EdgeS001G000082P07LogH4)) = q11EdgeS001G000082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P07LogY ^ 2) 3 2 q11EdgeS001G000082P07LogH4 q11EdgeS001G000082P07LogH3 q11EdgeS001G000082P07LogH4_exact hBridge32
theorem q11EdgeS001G000082P07LogH2_exact : hsum (q11EdgeS001G000082P07LogY ^ 2) 2 4 = q11EdgeS001G000082P07LogH2 := by
  have hBridge1 : q11EdgeS001G000082P07LogY = N3.frac (-197513244719) (2001510010833) := rfl
  have hInt2 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197513244719 : Int) * (-197513244719 : Int) * (4006042323464715777353889 : Int) = (39011481839427581388961 : Int) * 2001510010833 * 2001510010833 := rfl
  have hBridge6 : (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) = N3.frac (39011481839427581388961) (4006042323464715777353889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P07LogY ^ 2) = (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) := pow_two q11EdgeS001G000082P07LogY
  have hBridge8 : (q11EdgeS001G000082P07LogY ^ 2) = N3.frac (39011481839427581388961) (4006042323464715777353889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P07LogH2 = N3.frac (26375994514511491635426699401624698109277641174087972246986585117899648992) (130962068239411520498798234585336346154871151366309861371899629189846644085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P07LogH3 = N3.frac (6588142802130320858532030119277026271456924745045) (45767588240706464536127396946806077651484564580471) := rfl
  have hInt19 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45767588240706464536127396946806077651484564580471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26192413647882304099759646917067269230974230273261972274379925837969328817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39011481839427581388961 : Int) * (6588142802130320858532030119277026271456924745045 : Int) * (26192413647882304099759646917067269230974230273261972274379925837969328817 : Int) = (36716173325837507133410496911485775660682180165199994521331855986064035 : Int) * 4006042323464715777353889 * 45767588240706464536127396946806077651484564580471 := rfl
  have hBridge23 : ((q11EdgeS001G000082P07LogY ^ 2) * q11EdgeS001G000082P07LogH3) = N3.frac (36716173325837507133410496911485775660682180165199994521331855986064035) (26192413647882304099759646917067269230974230273261972274379925837969328817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26192413647882304099759646917067269230974230273261972274379925837969328817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130962068239411520498798234585336346154871151366309861371899629189846644085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26192413647882304099759646917067269230974230273261972274379925837969328817 + (36716173325837507133410496911485775660682180165199994521331855986064035 : Int) * 5) * (130962068239411520498798234585336346154871151366309861371899629189846644085 : Int) = (26375994514511491635426699401624698109277641174087972246986585117899648992 : Int) * 5 * 26192413647882304099759646917067269230974230273261972274379925837969328817 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082P07LogY ^ 2) * q11EdgeS001G000082P07LogH3)) = N3.frac (26375994514511491635426699401624698109277641174087972246986585117899648992) (130962068239411520498798234585336346154871151366309861371899629189846644085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130962068239411520498798234585336346154871151366309861371899629189846644085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130962068239411520498798234585336346154871151366309861371899629189846644085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26375994514511491635426699401624698109277641174087972246986585117899648992 : Int) * 130962068239411520498798234585336346154871151366309861371899629189846644085 = (26375994514511491635426699401624698109277641174087972246986585117899648992 : Int) * 130962068239411520498798234585336346154871151366309861371899629189846644085 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082P07LogY ^ 2) * q11EdgeS001G000082P07LogH3)) = q11EdgeS001G000082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P07LogY ^ 2) 2 3 q11EdgeS001G000082P07LogH3 q11EdgeS001G000082P07LogH2 q11EdgeS001G000082P07LogH3_exact hBridge32
theorem q11EdgeS001G000082P07LogH1_exact : hsum (q11EdgeS001G000082P07LogY ^ 2) 1 5 = q11EdgeS001G000082P07LogH1 := by
  have hBridge1 : q11EdgeS001G000082P07LogY = N3.frac (-197513244719) (2001510010833) := rfl
  have hInt2 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197513244719 : Int) * (-197513244719 : Int) * (4006042323464715777353889 : Int) = (39011481839427581388961 : Int) * 2001510010833 * 2001510010833 := rfl
  have hBridge6 : (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) = N3.frac (39011481839427581388961) (4006042323464715777353889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P07LogY ^ 2) = (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) := pow_two q11EdgeS001G000082P07LogY
  have hBridge8 : (q11EdgeS001G000082P07LogY ^ 2) = N3.frac (39011481839427581388961) (4006042323464715777353889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P07LogH1 = N3.frac (175908829342851968921501651808208502630929394963418827022599669211982177294700415455536636414776167) (524639588135556787077718980525067310615944206334048584634573253178608510760039261046168868073596565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P07LogH2 = N3.frac (26375994514511491635426699401624698109277641174087972246986585117899648992) (130962068239411520498798234585336346154871151366309861371899629189846644085) := rfl
  have hInt19 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130962068239411520498798234585336346154871151366309861371899629189846644085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (524639588135556787077718980525067310615944206334048584634573253178608510760039261046168868073596565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39011481839427581388961 : Int) * (26375994514511491635426699401624698109277641174087972246986585117899648992 : Int) * (524639588135556787077718980525067310615944206334048584634573253178608510760039261046168868073596565 : Int) = (1028966630999706562261991633186065758947992852069298811075251485779340374687328440147013723577312 : Int) * 4006042323464715777353889 * 130962068239411520498798234585336346154871151366309861371899629189846644085 := rfl
  have hBridge23 : ((q11EdgeS001G000082P07LogY ^ 2) * q11EdgeS001G000082P07LogH2) = N3.frac (1028966630999706562261991633186065758947992852069298811075251485779340374687328440147013723577312) (524639588135556787077718980525067310615944206334048584634573253178608510760039261046168868073596565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (524639588135556787077718980525067310615944206334048584634573253178608510760039261046168868073596565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (524639588135556787077718980525067310615944206334048584634573253178608510760039261046168868073596565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 524639588135556787077718980525067310615944206334048584634573253178608510760039261046168868073596565 + (1028966630999706562261991633186065758947992852069298811075251485779340374687328440147013723577312 : Int) * 3) * (524639588135556787077718980525067310615944206334048584634573253178608510760039261046168868073596565 : Int) = (175908829342851968921501651808208502630929394963418827022599669211982177294700415455536636414776167 : Int) * 3 * 524639588135556787077718980525067310615944206334048584634573253178608510760039261046168868073596565 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082P07LogY ^ 2) * q11EdgeS001G000082P07LogH2)) = N3.frac (175908829342851968921501651808208502630929394963418827022599669211982177294700415455536636414776167) (524639588135556787077718980525067310615944206334048584634573253178608510760039261046168868073596565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (524639588135556787077718980525067310615944206334048584634573253178608510760039261046168868073596565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (524639588135556787077718980525067310615944206334048584634573253178608510760039261046168868073596565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175908829342851968921501651808208502630929394963418827022599669211982177294700415455536636414776167 : Int) * 524639588135556787077718980525067310615944206334048584634573253178608510760039261046168868073596565 = (175908829342851968921501651808208502630929394963418827022599669211982177294700415455536636414776167 : Int) * 524639588135556787077718980525067310615944206334048584634573253178608510760039261046168868073596565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082P07LogY ^ 2) * q11EdgeS001G000082P07LogH2)) = q11EdgeS001G000082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P07LogY ^ 2) 1 4 q11EdgeS001G000082P07LogH2 q11EdgeS001G000082P07LogH1 q11EdgeS001G000082P07LogH2_exact hBridge32
theorem q11EdgeS001G000082P07LogH0_exact : hsum (q11EdgeS001G000082P07LogY ^ 2) 0 6 = q11EdgeS001G000082P07LogH0 := by
  have hBridge1 : q11EdgeS001G000082P07LogY = N3.frac (-197513244719) (2001510010833) := rfl
  have hInt2 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197513244719 : Int) * (-197513244719 : Int) * (4006042323464715777353889 : Int) = (39011481839427581388961 : Int) * 2001510010833 * 2001510010833 := rfl
  have hBridge6 : (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) = N3.frac (39011481839427581388961) (4006042323464715777353889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P07LogY ^ 2) = (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) := pow_two q11EdgeS001G000082P07LogY
  have hBridge8 : (q11EdgeS001G000082P07LogY ^ 2) = N3.frac (39011481839427581388961) (4006042323464715777353889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P07LogH0 = N3.frac (2108590858737441079465908633387855096788731000110110406359289141494730213052200046639587902884326099286526453599992799483772) (2101728394636137444234281159123982199995761104710067711906089530076856062334777444743386835519767050669820070442203019791285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P07LogH1 = N3.frac (175908829342851968921501651808208502630929394963418827022599669211982177294700415455536636414776167) (524639588135556787077718980525067310615944206334048584634573253178608510760039261046168868073596565) := rfl
  have hInt19 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (524639588135556787077718980525067310615944206334048584634573253178608510760039261046168868073596565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2101728394636137444234281159123982199995761104710067711906089530076856062334777444743386835519767050669820070442203019791285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39011481839427581388961 : Int) * (175908829342851968921501651808208502630929394963418827022599669211982177294700415455536636414776167 : Int) * (2101728394636137444234281159123982199995761104710067711906089530076856062334777444743386835519767050669820070442203019791285 : Int) = (6862464101303635231627474263872896792969895400042694453199611417874150717422601896201067364559048616706383157789779692487 : Int) * 4006042323464715777353889 * 524639588135556787077718980525067310615944206334048584634573253178608510760039261046168868073596565 := rfl
  have hBridge23 : ((q11EdgeS001G000082P07LogY ^ 2) * q11EdgeS001G000082P07LogH1) = N3.frac (6862464101303635231627474263872896792969895400042694453199611417874150717422601896201067364559048616706383157789779692487) (2101728394636137444234281159123982199995761104710067711906089530076856062334777444743386835519767050669820070442203019791285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2101728394636137444234281159123982199995761104710067711906089530076856062334777444743386835519767050669820070442203019791285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2101728394636137444234281159123982199995761104710067711906089530076856062334777444743386835519767050669820070442203019791285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2101728394636137444234281159123982199995761104710067711906089530076856062334777444743386835519767050669820070442203019791285 + (6862464101303635231627474263872896792969895400042694453199611417874150717422601896201067364559048616706383157789779692487 : Int) * 1) * (2101728394636137444234281159123982199995761104710067711906089530076856062334777444743386835519767050669820070442203019791285 : Int) = (2108590858737441079465908633387855096788731000110110406359289141494730213052200046639587902884326099286526453599992799483772 : Int) * 1 * 2101728394636137444234281159123982199995761104710067711906089530076856062334777444743386835519767050669820070442203019791285 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082P07LogY ^ 2) * q11EdgeS001G000082P07LogH1)) = N3.frac (2108590858737441079465908633387855096788731000110110406359289141494730213052200046639587902884326099286526453599992799483772) (2101728394636137444234281159123982199995761104710067711906089530076856062334777444743386835519767050669820070442203019791285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2101728394636137444234281159123982199995761104710067711906089530076856062334777444743386835519767050669820070442203019791285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2101728394636137444234281159123982199995761104710067711906089530076856062334777444743386835519767050669820070442203019791285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2108590858737441079465908633387855096788731000110110406359289141494730213052200046639587902884326099286526453599992799483772 : Int) * 2101728394636137444234281159123982199995761104710067711906089530076856062334777444743386835519767050669820070442203019791285 = (2108590858737441079465908633387855096788731000110110406359289141494730213052200046639587902884326099286526453599992799483772 : Int) * 2101728394636137444234281159123982199995761104710067711906089530076856062334777444743386835519767050669820070442203019791285 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082P07LogY ^ 2) * q11EdgeS001G000082P07LogH1)) = q11EdgeS001G000082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P07LogY ^ 2) 0 5 q11EdgeS001G000082P07LogH1 q11EdgeS001G000082P07LogH0 q11EdgeS001G000082P07LogH1_exact hBridge32
theorem q11EdgeS001G000082P07LogP0_exact : (q11EdgeS001G000082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G000082P07LogP0 := by
  have hBridge1 : q11EdgeS001G000082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G000082P07LogP1_exact : (q11EdgeS001G000082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G000082P07LogP1 := by
  have hBridge1 : q11EdgeS001G000082P07LogP1 = N3.frac (39011481839427581388961) (4006042323464715777353889) := rfl
  have hBridge2 : q11EdgeS001G000082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082P07LogY = N3.frac (-197513244719) (2001510010833) := rfl
  have hInt4 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197513244719 : Int) * (-197513244719 : Int) * (4006042323464715777353889 : Int) = (39011481839427581388961 : Int) * 2001510010833 * 2001510010833 := rfl
  have hBridge8 : (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) = N3.frac (39011481839427581388961) (4006042323464715777353889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P07LogY ^ 2) = (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) := pow_two q11EdgeS001G000082P07LogY
  have hBridge10 : (q11EdgeS001G000082P07LogY ^ 2) = N3.frac (39011481839427581388961) (4006042323464715777353889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39011481839427581388961 : Int) * (4006042323464715777353889 : Int) = (39011481839427581388961 : Int) * 1 * 4006042323464715777353889 := rfl
  have hBridge15 : (q11EdgeS001G000082P07LogP0 * (q11EdgeS001G000082P07LogY ^ 2)) = N3.frac (39011481839427581388961) (4006042323464715777353889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39011481839427581388961 : Int) * 4006042323464715777353889 = (39011481839427581388961 : Int) * 4006042323464715777353889 := rfl
  have hBridge19 : (q11EdgeS001G000082P07LogP0 * (q11EdgeS001G000082P07LogY ^ 2)) = q11EdgeS001G000082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P07LogY ^ 2) 0 q11EdgeS001G000082P07LogP0 q11EdgeS001G000082P07LogP1 q11EdgeS001G000082P07LogP0_exact hBridge19
theorem q11EdgeS001G000082P07LogP2_exact : (q11EdgeS001G000082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G000082P07LogP2 := by
  have hBridge1 : q11EdgeS001G000082P07LogP2 = N3.frac (1521895715307987989101475719002743817972659521) (16048375097390578473707009319009923332338743424321) := rfl
  have hBridge2 : q11EdgeS001G000082P07LogP1 = N3.frac (39011481839427581388961) (4006042323464715777353889) := rfl
  have hBridge3 : q11EdgeS001G000082P07LogY = N3.frac (-197513244719) (2001510010833) := rfl
  have hInt4 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197513244719 : Int) * (-197513244719 : Int) * (4006042323464715777353889 : Int) = (39011481839427581388961 : Int) * 2001510010833 * 2001510010833 := rfl
  have hBridge8 : (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) = N3.frac (39011481839427581388961) (4006042323464715777353889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P07LogY ^ 2) = (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) := pow_two q11EdgeS001G000082P07LogY
  have hBridge10 : (q11EdgeS001G000082P07LogY ^ 2) = N3.frac (39011481839427581388961) (4006042323464715777353889) := hBridge9.trans hBridge8
  have hInt11 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16048375097390578473707009319009923332338743424321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39011481839427581388961 : Int) * (39011481839427581388961 : Int) * (16048375097390578473707009319009923332338743424321 : Int) = (1521895715307987989101475719002743817972659521 : Int) * 4006042323464715777353889 * 4006042323464715777353889 := rfl
  have hBridge15 : (q11EdgeS001G000082P07LogP1 * (q11EdgeS001G000082P07LogY ^ 2)) = N3.frac (1521895715307987989101475719002743817972659521) (16048375097390578473707009319009923332338743424321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16048375097390578473707009319009923332338743424321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16048375097390578473707009319009923332338743424321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1521895715307987989101475719002743817972659521 : Int) * 16048375097390578473707009319009923332338743424321 = (1521895715307987989101475719002743817972659521 : Int) * 16048375097390578473707009319009923332338743424321 := rfl
  have hBridge19 : (q11EdgeS001G000082P07LogP1 * (q11EdgeS001G000082P07LogY ^ 2)) = q11EdgeS001G000082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P07LogY ^ 2) 1 q11EdgeS001G000082P07LogP1 q11EdgeS001G000082P07LogP2 q11EdgeS001G000082P07LogP1_exact hBridge19
theorem q11EdgeS001G000082P07LogP3_exact : (q11EdgeS001G000082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G000082P07LogP3 := by
  have hBridge1 : q11EdgeS001G000082P07LogP3 = N3.frac (59371407059240222012267534074253321964315938045480745032112320947681) (64290469862983837335773678796437842657845837943461204673477999784106534369) := rfl
  have hBridge2 : q11EdgeS001G000082P07LogP2 = N3.frac (1521895715307987989101475719002743817972659521) (16048375097390578473707009319009923332338743424321) := rfl
  have hBridge3 : q11EdgeS001G000082P07LogY = N3.frac (-197513244719) (2001510010833) := rfl
  have hInt4 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197513244719 : Int) * (-197513244719 : Int) * (4006042323464715777353889 : Int) = (39011481839427581388961 : Int) * 2001510010833 * 2001510010833 := rfl
  have hBridge8 : (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) = N3.frac (39011481839427581388961) (4006042323464715777353889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P07LogY ^ 2) = (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) := pow_two q11EdgeS001G000082P07LogY
  have hBridge10 : (q11EdgeS001G000082P07LogY ^ 2) = N3.frac (39011481839427581388961) (4006042323464715777353889) := hBridge9.trans hBridge8
  have hInt11 : (16048375097390578473707009319009923332338743424321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64290469862983837335773678796437842657845837943461204673477999784106534369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1521895715307987989101475719002743817972659521 : Int) * (39011481839427581388961 : Int) * (64290469862983837335773678796437842657845837943461204673477999784106534369 : Int) = (59371407059240222012267534074253321964315938045480745032112320947681 : Int) * 16048375097390578473707009319009923332338743424321 * 4006042323464715777353889 := rfl
  have hBridge15 : (q11EdgeS001G000082P07LogP2 * (q11EdgeS001G000082P07LogY ^ 2)) = N3.frac (59371407059240222012267534074253321964315938045480745032112320947681) (64290469862983837335773678796437842657845837943461204673477999784106534369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64290469862983837335773678796437842657845837943461204673477999784106534369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64290469862983837335773678796437842657845837943461204673477999784106534369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59371407059240222012267534074253321964315938045480745032112320947681 : Int) * 64290469862983837335773678796437842657845837943461204673477999784106534369 = (59371407059240222012267534074253321964315938045480745032112320947681 : Int) * 64290469862983837335773678796437842657845837943461204673477999784106534369 := rfl
  have hBridge19 : (q11EdgeS001G000082P07LogP2 * (q11EdgeS001G000082P07LogY ^ 2)) = q11EdgeS001G000082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P07LogY ^ 2) 2 q11EdgeS001G000082P07LogP2 q11EdgeS001G000082P07LogP3 q11EdgeS001G000082P07LogP2_exact hBridge19
theorem q11EdgeS001G000082P07LogP4_exact : (q11EdgeS001G000082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G000082P07LogP4 := by
  have hBridge1 : q11EdgeS001G000082P07LogP4 = N3.frac (2316166568272812426864861795284410505896926653833991778512155561008408287403929857791949441) (257550343266546059110880226803214861575099883109442032456972324287680541645837455422664717054311041) := rfl
  have hBridge2 : q11EdgeS001G000082P07LogP3 = N3.frac (59371407059240222012267534074253321964315938045480745032112320947681) (64290469862983837335773678796437842657845837943461204673477999784106534369) := rfl
  have hBridge3 : q11EdgeS001G000082P07LogY = N3.frac (-197513244719) (2001510010833) := rfl
  have hInt4 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197513244719 : Int) * (-197513244719 : Int) * (4006042323464715777353889 : Int) = (39011481839427581388961 : Int) * 2001510010833 * 2001510010833 := rfl
  have hBridge8 : (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) = N3.frac (39011481839427581388961) (4006042323464715777353889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P07LogY ^ 2) = (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) := pow_two q11EdgeS001G000082P07LogY
  have hBridge10 : (q11EdgeS001G000082P07LogY ^ 2) = N3.frac (39011481839427581388961) (4006042323464715777353889) := hBridge9.trans hBridge8
  have hInt11 : (64290469862983837335773678796437842657845837943461204673477999784106534369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257550343266546059110880226803214861575099883109442032456972324287680541645837455422664717054311041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59371407059240222012267534074253321964315938045480745032112320947681 : Int) * (39011481839427581388961 : Int) * (257550343266546059110880226803214861575099883109442032456972324287680541645837455422664717054311041 : Int) = (2316166568272812426864861795284410505896926653833991778512155561008408287403929857791949441 : Int) * 64290469862983837335773678796437842657845837943461204673477999784106534369 * 4006042323464715777353889 := rfl
  have hBridge15 : (q11EdgeS001G000082P07LogP3 * (q11EdgeS001G000082P07LogY ^ 2)) = N3.frac (2316166568272812426864861795284410505896926653833991778512155561008408287403929857791949441) (257550343266546059110880226803214861575099883109442032456972324287680541645837455422664717054311041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (257550343266546059110880226803214861575099883109442032456972324287680541645837455422664717054311041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (257550343266546059110880226803214861575099883109442032456972324287680541645837455422664717054311041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2316166568272812426864861795284410505896926653833991778512155561008408287403929857791949441 : Int) * 257550343266546059110880226803214861575099883109442032456972324287680541645837455422664717054311041 = (2316166568272812426864861795284410505896926653833991778512155561008408287403929857791949441 : Int) * 257550343266546059110880226803214861575099883109442032456972324287680541645837455422664717054311041 := rfl
  have hBridge19 : (q11EdgeS001G000082P07LogP3 * (q11EdgeS001G000082P07LogY ^ 2)) = q11EdgeS001G000082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P07LogY ^ 2) 3 q11EdgeS001G000082P07LogP3 q11EdgeS001G000082P07LogP4 q11EdgeS001G000082P07LogP3_exact hBridge19
theorem q11EdgeS001G000082P07LogP5_exact : (q11EdgeS001G000082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G000082P07LogP5 := by
  have hBridge1 : q11EdgeS001G000082P07LogP5 = N3.frac (90357090015264125306419193606235415127691768846101318568049747349593658579153577493808443867422202949546667520801) (1031757575548649290805919841751773079997919087766760513117534860219547521509799836510389901073340188510638943671626936988449) := rfl
  have hBridge2 : q11EdgeS001G000082P07LogP4 = N3.frac (2316166568272812426864861795284410505896926653833991778512155561008408287403929857791949441) (257550343266546059110880226803214861575099883109442032456972324287680541645837455422664717054311041) := rfl
  have hBridge3 : q11EdgeS001G000082P07LogY = N3.frac (-197513244719) (2001510010833) := rfl
  have hInt4 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197513244719 : Int) * (-197513244719 : Int) * (4006042323464715777353889 : Int) = (39011481839427581388961 : Int) * 2001510010833 * 2001510010833 := rfl
  have hBridge8 : (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) = N3.frac (39011481839427581388961) (4006042323464715777353889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P07LogY ^ 2) = (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) := pow_two q11EdgeS001G000082P07LogY
  have hBridge10 : (q11EdgeS001G000082P07LogY ^ 2) = N3.frac (39011481839427581388961) (4006042323464715777353889) := hBridge9.trans hBridge8
  have hInt11 : (257550343266546059110880226803214861575099883109442032456972324287680541645837455422664717054311041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1031757575548649290805919841751773079997919087766760513117534860219547521509799836510389901073340188510638943671626936988449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2316166568272812426864861795284410505896926653833991778512155561008408287403929857791949441 : Int) * (39011481839427581388961 : Int) * (1031757575548649290805919841751773079997919087766760513117534860219547521509799836510389901073340188510638943671626936988449 : Int) = (90357090015264125306419193606235415127691768846101318568049747349593658579153577493808443867422202949546667520801 : Int) * 257550343266546059110880226803214861575099883109442032456972324287680541645837455422664717054311041 * 4006042323464715777353889 := rfl
  have hBridge15 : (q11EdgeS001G000082P07LogP4 * (q11EdgeS001G000082P07LogY ^ 2)) = N3.frac (90357090015264125306419193606235415127691768846101318568049747349593658579153577493808443867422202949546667520801) (1031757575548649290805919841751773079997919087766760513117534860219547521509799836510389901073340188510638943671626936988449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1031757575548649290805919841751773079997919087766760513117534860219547521509799836510389901073340188510638943671626936988449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1031757575548649290805919841751773079997919087766760513117534860219547521509799836510389901073340188510638943671626936988449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90357090015264125306419193606235415127691768846101318568049747349593658579153577493808443867422202949546667520801 : Int) * 1031757575548649290805919841751773079997919087766760513117534860219547521509799836510389901073340188510638943671626936988449 = (90357090015264125306419193606235415127691768846101318568049747349593658579153577493808443867422202949546667520801 : Int) * 1031757575548649290805919841751773079997919087766760513117534860219547521509799836510389901073340188510638943671626936988449 := rfl
  have hBridge19 : (q11EdgeS001G000082P07LogP4 * (q11EdgeS001G000082P07LogY ^ 2)) = q11EdgeS001G000082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P07LogY ^ 2) 4 q11EdgeS001G000082P07LogP4 q11EdgeS001G000082P07LogP5 q11EdgeS001G000082P07LogP4_exact hBridge19
theorem q11EdgeS001G000082P07LogP6_exact : (q11EdgeS001G000082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G000082P07LogP6 := by
  have hBridge1 : q11EdgeS001G000082P07LogP6 = N3.frac (3524963976193999667230793420880471282944037015640114452968529154420271646258900717365819343303326957918114441346476961336871957939277761) (4133264515203233028214304078133773363097137052399803518916086218144421459196175715514188869909564287943493735510541859289241706140752502163778228161) := rfl
  have hBridge2 : q11EdgeS001G000082P07LogP5 = N3.frac (90357090015264125306419193606235415127691768846101318568049747349593658579153577493808443867422202949546667520801) (1031757575548649290805919841751773079997919087766760513117534860219547521509799836510389901073340188510638943671626936988449) := rfl
  have hBridge3 : q11EdgeS001G000082P07LogY = N3.frac (-197513244719) (2001510010833) := rfl
  have hInt4 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197513244719 : Int) * (-197513244719 : Int) * (4006042323464715777353889 : Int) = (39011481839427581388961 : Int) * 2001510010833 * 2001510010833 := rfl
  have hBridge8 : (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) = N3.frac (39011481839427581388961) (4006042323464715777353889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P07LogY ^ 2) = (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) := pow_two q11EdgeS001G000082P07LogY
  have hBridge10 : (q11EdgeS001G000082P07LogY ^ 2) = N3.frac (39011481839427581388961) (4006042323464715777353889) := hBridge9.trans hBridge8
  have hInt11 : (1031757575548649290805919841751773079997919087766760513117534860219547521509799836510389901073340188510638943671626936988449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4133264515203233028214304078133773363097137052399803518916086218144421459196175715514188869909564287943493735510541859289241706140752502163778228161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90357090015264125306419193606235415127691768846101318568049747349593658579153577493808443867422202949546667520801 : Int) * (39011481839427581388961 : Int) * (4133264515203233028214304078133773363097137052399803518916086218144421459196175715514188869909564287943493735510541859289241706140752502163778228161 : Int) = (3524963976193999667230793420880471282944037015640114452968529154420271646258900717365819343303326957918114441346476961336871957939277761 : Int) * 1031757575548649290805919841751773079997919087766760513117534860219547521509799836510389901073340188510638943671626936988449 * 4006042323464715777353889 := rfl
  have hBridge15 : (q11EdgeS001G000082P07LogP5 * (q11EdgeS001G000082P07LogY ^ 2)) = N3.frac (3524963976193999667230793420880471282944037015640114452968529154420271646258900717365819343303326957918114441346476961336871957939277761) (4133264515203233028214304078133773363097137052399803518916086218144421459196175715514188869909564287943493735510541859289241706140752502163778228161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4133264515203233028214304078133773363097137052399803518916086218144421459196175715514188869909564287943493735510541859289241706140752502163778228161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4133264515203233028214304078133773363097137052399803518916086218144421459196175715514188869909564287943493735510541859289241706140752502163778228161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3524963976193999667230793420880471282944037015640114452968529154420271646258900717365819343303326957918114441346476961336871957939277761 : Int) * 4133264515203233028214304078133773363097137052399803518916086218144421459196175715514188869909564287943493735510541859289241706140752502163778228161 = (3524963976193999667230793420880471282944037015640114452968529154420271646258900717365819343303326957918114441346476961336871957939277761 : Int) * 4133264515203233028214304078133773363097137052399803518916086218144421459196175715514188869909564287943493735510541859289241706140752502163778228161 := rfl
  have hBridge19 : (q11EdgeS001G000082P07LogP5 * (q11EdgeS001G000082P07LogY ^ 2)) = q11EdgeS001G000082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P07LogY ^ 2) 5 q11EdgeS001G000082P07LogP5 q11EdgeS001G000082P07LogP6 q11EdgeS001G000082P07LogP5_exact hBridge19
def q11EdgeS001G000082P07LogPositive : QI := ⟨((544410562903 : Rat) / 1099511627776), ((544410562905 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G000082P07LogPositive_exact : logPos q11EdgeS001G000082P07LogArgument q11EdgeS001G000082P07LogK = q11EdgeS001G000082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G000082P07LogArgument q11EdgeS001G000082P07LogK q11EdgeS001G000082P07LogDown q11EdgeS001G000082P07LogUp q11EdgeS001G000082P07LogY q11EdgeS001G000082P07LogH0 q11EdgeS001G000082P07LogP6 q11EdgeS001G000082P07LogPositive
    q11EdgeS001G000082P07LogDown_exact q11EdgeS001G000082P07LogUp_exact q11EdgeS001G000082P07LogY_exact q11EdgeS001G000082P07LogH0_exact q11EdgeS001G000082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P07LogDown = N3.frac (901998383057) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G000082P07LogUp = N3.frac (450999191529) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G000082P07LogY = N3.frac (-197513244719) (2001510010833) := rfl
  have hBridge7 : q11EdgeS001G000082P07LogH0 = N3.frac (2108590858737441079465908633387855096788731000110110406359289141494730213052200046639587902884326099286526453599992799483772) (2101728394636137444234281159123982199995761104710067711906089530076856062334777444743386835519767050669820070442203019791285) := rfl
  have hBridge8 : q11EdgeS001G000082P07LogP6 = N3.frac (3524963976193999667230793420880471282944037015640114452968529154420271646258900717365819343303326957918114441346476961336871957939277761) (4133264515203233028214304078133773363097137052399803518916086218144421459196175715514188869909564287943493735510541859289241706140752502163778228161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (901998383057 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 901998383056 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G000082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2001510010833 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001510010832 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-197513244719 : Int) * 1 < (0 : Int) * 2001510010833 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197513244718 rfl
  have hBridge16 : q11EdgeS001G000082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G000082P07LogY) = N3.frac (197513244719) (2001510010833) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-197513244719) (2001510010833))
  have hInt18 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2101728394636137444234281159123982199995761104710067711906089530076856062334777444743386835519767050669820070442203019791285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4206630421916199155102633016188209409903614981242327673381320778422796056646262126700980244066278538771788029096934589242840153748990405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-197513244719 : Int) * (2108590858737441079465908633387855096788731000110110406359289141494730213052200046639587902884326099286526453599992799483772 : Int) * (4206630421916199155102633016188209409903614981242327673381320778422796056646262126700980244066278538771788029096934589242840153748990405 : Int) = (-416474622294054559296393537724030277774544057066209852637350810042928066019462195733268139055703906797778390729362576341076155905200068 : Int) * 2001510010833 * 2101728394636137444234281159123982199995761104710067711906089530076856062334777444743386835519767050669820070442203019791285 := rfl
  have hBridge22 : (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogH0) = N3.frac (-416474622294054559296393537724030277774544057066209852637350810042928066019462195733268139055703906797778390729362576341076155905200068) (4206630421916199155102633016188209409903614981242327673381320778422796056646262126700980244066278538771788029096934589242840153748990405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4206630421916199155102633016188209409903614981242327673381320778422796056646262126700980244066278538771788029096934589242840153748990405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4206630421916199155102633016188209409903614981242327673381320778422796056646262126700980244066278538771788029096934589242840153748990405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-416474622294054559296393537724030277774544057066209852637350810042928066019462195733268139055703906797778390729362576341076155905200068 : Int) * (4206630421916199155102633016188209409903614981242327673381320778422796056646262126700980244066278538771788029096934589242840153748990405 : Int) = (-832949244588109118592787075448060555549088114132419705274701620085856132038924391466536278111407813595556781458725152682152311810400136 : Int) * 1 * 4206630421916199155102633016188209409903614981242327673381320778422796056646262126700980244066278538771788029096934589242840153748990405 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogH0)) = N3.frac (-832949244588109118592787075448060555549088114132419705274701620085856132038924391466536278111407813595556781458725152682152311810400136) (4206630421916199155102633016188209409903614981242327673381320778422796056646262126700980244066278538771788029096934589242840153748990405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4133264515203233028214304078133773363097137052399803518916086218144421459196175715514188869909564287943493735510541859289241706140752502163778228161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8272770304600077431497835150071084802395717624180016429792807246896202995954255323830975691177900045692092077853572273571710128938132943228595617386732655668113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197513244719 : Int) * (3524963976193999667230793420880471282944037015640114452968529154420271646258900717365819343303326957918114441346476961336871957939277761 : Int) * (8272770304600077431497835150071084802395717624180016429792807246896202995954255323830975691177900045692092077853572273571710128938132943228595617386732655668113 : Int) = (696227072455664746493160265990899688956177473851920356382341914882497254241991258220999728999813891286150352416714675933025092426429243350507394159 : Int) * 2001510010833 * 4133264515203233028214304078133773363097137052399803518916086218144421459196175715514188869909564287943493735510541859289241706140752502163778228161 := rfl
  have hBridge32 : ((-q11EdgeS001G000082P07LogY) * q11EdgeS001G000082P07LogP6) = N3.frac (696227072455664746493160265990899688956177473851920356382341914882497254241991258220999728999813891286150352416714675933025092426429243350507394159) (8272770304600077431497835150071084802395717624180016429792807246896202995954255323830975691177900045692092077853572273571710128938132943228595617386732655668113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2001510010833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-197513244719 : Int) * (-197513244719 : Int) * (4006042323464715777353889 : Int) = (39011481839427581388961 : Int) * 2001510010833 * 2001510010833 := rfl
  have hBridge37 : (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) = N3.frac (39011481839427581388961) (4006042323464715777353889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G000082P07LogY ^ 2) = (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogY) := pow_two q11EdgeS001G000082P07LogY
  have hBridge39 : (q11EdgeS001G000082P07LogY ^ 2) = N3.frac (39011481839427581388961) (4006042323464715777353889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4006042323464715777353889 - (39011481839427581388961 : Int) * 1) * (4006042323464715777353889 : Int) = (3967030841625288195964928 : Int) * 1 * 4006042323464715777353889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G000082P07LogY ^ 2)) = N3.frac (3967030841625288195964928) (4006042323464715777353889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8272770304600077431497835150071084802395717624180016429792807246896202995954255323830975691177900045692092077853572273571710128938132943228595617386732655668113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4006042323464715777353889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8192208742229827986578894513243561062792249398054953506912489770426676636844096163201602219276031429221593769709786430376926137454328722085128421488542168907776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3967030841625288195964928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (696227072455664746493160265990899688956177473851920356382341914882497254241991258220999728999813891286150352416714675933025092426429243350507394159 : Int) * 4006042323464715777353889 * (8192208742229827986578894513243561062792249398054953506912489770426676636844096163201602219276031429221593769709786430376926137454328722085128421488542168907776 : Int) = (696227072455664746493160265990899688956177473851920356382341914882497254241991258220999728999813891286150352416714675933025092426429243350507394159 : Int) * 8272770304600077431497835150071084802395717624180016429792807246896202995954255323830975691177900045692092077853572273571710128938132943228595617386732655668113 * (3967030841625288195964928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G000082P07LogY) * q11EdgeS001G000082P07LogP6) / ((1 : Rat) - (q11EdgeS001G000082P07LogY ^ 2))) = N3.frac (696227072455664746493160265990899688956177473851920356382341914882497254241991258220999728999813891286150352416714675933025092426429243350507394159) (8192208742229827986578894513243561062792249398054953506912489770426676636844096163201602219276031429221593769709786430376926137454328722085128421488542168907776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8192208742229827986578894513243561062792249398054953506912489770426676636844096163201602219276031429221593769709786430376926137454328722085128421488542168907776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4096104371114913993289447256621780531396124699027476753456244885213338318422048081600801109638015714610796884854893215188463068727164361042564210744271084453888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (696227072455664746493160265990899688956177473851920356382341914882497254241991258220999728999813891286150352416714675933025092426429243350507394159 : Int) * (4096104371114913993289447256621780531396124699027476753456244885213338318422048081600801109638015714610796884854893215188463068727164361042564210744271084453888 : Int) = (696227072455664746493160265990899688956177473851920356382341914882497254241991258220999728999813891286150352416714675933025092426429243350507394159 : Int) * 1 * 8192208742229827986578894513243561062792249398054953506912489770426676636844096163201602219276031429221593769709786430376926137454328722085128421488542168907776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G000082P07LogY) * q11EdgeS001G000082P07LogP6) / ((1 : Rat) - (q11EdgeS001G000082P07LogY ^ 2)))) = N3.frac (696227072455664746493160265990899688956177473851920356382341914882497254241991258220999728999813891286150352416714675933025092426429243350507394159) (4096104371114913993289447256621780531396124699027476753456244885213338318422048081600801109638015714610796884854893215188463068727164361042564210744271084453888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G000082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G000082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G000082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G000082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((450999191529 : Int) * 1099511627776 - (901998383057 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G000082P07LogUp - q11EdgeS001G000082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901998383057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (901998383057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (901998383057 : Int) = (1 : Int) * 1099511627776 * (901998383057 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G000082P07LogUp - q11EdgeS001G000082P07LogDown) / q11EdgeS001G000082P07LogDown) = N3.frac (1) (901998383057) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4206630421916199155102633016188209409903614981242327673381320778422796056646262126700980244066278538771788029096934589242840153748990405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4096104371114913993289447256621780531396124699027476753456244885213338318422048081600801109638015714610796884854893215188463068727164361042564210744271084453888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (225285740411320269630919599114197929226786858446511221440093468686733607513212644488044061030090864303593828667019126835365468779994039857341031590934909644963840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-832949244588109118592787075448060555549088114132419705274701620085856132038924391466536278111407813595556781458725152682152311810400136 : Int) * 4096104371114913993289447256621780531396124699027476753456244885213338318422048081600801109638015714610796884854893215188463068727164361042564210744271084453888 - (696227072455664746493160265990899688956177473851920356382341914882497254241991258220999728999813891286150352416714675933025092426429243350507394159 : Int) * 4206630421916199155102633016188209409903614981242327673381320778422796056646262126700980244066278538771788029096934589242840153748990405) * (225285740411320269630919599114197929226786858446511221440093468686733607513212644488044061030090864303593828667019126835365468779994039857341031590934909644963840 : Int) = (-44608527127696738857416837306896736702022244248722479972713873880847427538636152684514375879309941346924201873209323695870935817034162635501340698554311989486553 : Int) * 4206630421916199155102633016188209409903614981242327673381320778422796056646262126700980244066278538771788029096934589242840153748990405 * 4096104371114913993289447256621780531396124699027476753456244885213338318422048081600801109638015714610796884854893215188463068727164361042564210744271084453888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P07LogY) * q11EdgeS001G000082P07LogP6) / ((1 : Rat) - (q11EdgeS001G000082P07LogY ^ 2))))) = N3.frac (-44608527127696738857416837306896736702022244248722479972713873880847427538636152684514375879309941346924201873209323695870935817034162635501340698554311989486553) (225285740411320269630919599114197929226786858446511221440093468686733607513212644488044061030090864303593828667019126835365468779994039857341031590934909644963840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G000082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (225285740411320269630919599114197929226786858446511221440093468686733607513212644488044061030090864303593828667019126835365468779994039857341031590934909644963840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (21484922448284174883930168067378800318411527485514757293710085743592606307336105774692922690400206022605307451917565043961092832564739213689902457326403584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-44608527127696738857416837306896736702022244248722479972713873880847427538636152684514375879309941346924201873209323695870935817034162635501340698554311989486553 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 225285740411320269630919599114197929226786858446511221440093468686733607513212644488044061030090864303593828667019126835365468779994039857341031590934909644963840) * (21484922448284174883930168067378800318411527485514757293710085743592606307336105774692922690400206022605307451917565043961092832564739213689902457326403584000000000000000000000 : Int) = (10638012758137668584437312398320121690713291715928057577551227446481324918133531101680221450140007753324316510471243829171244886024726099273034457619456164126487126486531734903 : Int) * 225285740411320269630919599114197929226786858446511221440093468686733607513212644488044061030090864303593828667019126835365468779994039857341031590934909644963840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P07LogY) * q11EdgeS001G000082P07LogP6) / ((1 : Rat) - (q11EdgeS001G000082P07LogY ^ 2))))) + ((q11EdgeS001G000082P07LogK : Rat) * L2.lo)) = N3.frac (10638012758137668584437312398320121690713291715928057577551227446481324918133531101680221450140007753324316510471243829171244886024726099273034457619456164126487126486531734903) (21484922448284174883930168067378800318411527485514757293710085743592606307336105774692922690400206022605307451917565043961092832564739213689902457326403584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4206630421916199155102633016188209409903614981242327673381320778422796056646262126700980244066278538771788029096934589242840153748990405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4096104371114913993289447256621780531396124699027476753456244885213338318422048081600801109638015714610796884854893215188463068727164361042564210744271084453888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (225285740411320269630919599114197929226786858446511221440093468686733607513212644488044061030090864303593828667019126835365468779994039857341031590934909644963840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-832949244588109118592787075448060555549088114132419705274701620085856132038924391466536278111407813595556781458725152682152311810400136 : Int) * 4096104371114913993289447256621780531396124699027476753456244885213338318422048081600801109638015714610796884854893215188463068727164361042564210744271084453888 + (696227072455664746493160265990899688956177473851920356382341914882497254241991258220999728999813891286150352416714675933025092426429243350507394159 : Int) * 4206630421916199155102633016188209409903614981242327673381320778422796056646262126700980244066278538771788029096934589242840153748990405) * (225285740411320269630919599114197929226786858446511221440093468686733607513212644488044061030090864303593828667019126835365468779994039857341031590934909644963840 : Int) = (-44608527127620153879446714184782489072763245282937300450590162641645369927999077986547756840905631376734222345167847157105097202681529875334433481785756176129063 : Int) * 4206630421916199155102633016188209409903614981242327673381320778422796056646262126700980244066278538771788029096934589242840153748990405 * 4096104371114913993289447256621780531396124699027476753456244885213338318422048081600801109638015714610796884854893215188463068727164361042564210744271084453888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P07LogY) * q11EdgeS001G000082P07LogP6) / ((1 : Rat) - (q11EdgeS001G000082P07LogY ^ 2))))) = N3.frac (-44608527127620153879446714184782489072763245282937300450590162641645369927999077986547756840905631376734222345167847157105097202681529875334433481785756176129063) (225285740411320269630919599114197929226786858446511221440093468686733607513212644488044061030090864303593828667019126835365468779994039857341031590934909644963840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (225285740411320269630919599114197929226786858446511221440093468686733607513212644488044061030090864303593828667019126835365468779994039857341031590934909644963840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901998383057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (225285740411320269630919599114197929226786858446511221440093468686733607513212644488044061030090864303593828667019126835365468779994039857341031590934909644963840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-44608527127620153879446714184782489072763245282937300450590162641645369927999077986547756840905631376734222345167847157105097202681529875334433481785756176129063 : Int) * 901998383057 + (1 : Int) * 225285740411320269630919599114197929226786858446511221440093468686733607513212644488044061030090864303593828667019126835365468779994039857341031590934909644963840) * (225285740411320269630919599114197929226786858446511221440093468686733607513212644488044061030090864303593828667019126835365468779994039857341031590934909644963840 : Int) = (-44608527127370390970063445607685634908868721713835958707932365945674353916747109151397582939890462762321943234372485654387543526999979447027129448133375779707943 : Int) * 225285740411320269630919599114197929226786858446511221440093468686733607513212644488044061030090864303593828667019126835365468779994039857341031590934909644963840 * 901998383057 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P07LogY) * q11EdgeS001G000082P07LogP6) / ((1 : Rat) - (q11EdgeS001G000082P07LogY ^ 2))))) + ((q11EdgeS001G000082P07LogUp - q11EdgeS001G000082P07LogDown) / q11EdgeS001G000082P07LogDown)) = N3.frac (-44608527127370390970063445607685634908868721713835958707932365945674353916747109151397582939890462762321943234372485654387543526999979447027129448133375779707943) (225285740411320269630919599114197929226786858446511221440093468686733607513212644488044061030090864303593828667019126835365468779994039857341031590934909644963840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G000082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (225285740411320269630919599114197929226786858446511221440093468686733607513212644488044061030090864303593828667019126835365468779994039857341031590934909644963840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (21484922448284174883930168067378800318411527485514757293710085743592606307336105774692922690400206022605307451917565043961092832564739213689902457326403584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-44608527127370390970063445607685634908868721713835958707932365945674353916747109151397582939890462762321943234372485654387543526999979447027129448133375779707943 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 225285740411320269630919599114197929226786858446511221440093468686733607513212644488044061030090864303593828667019126835365468779994039857341031590934909644963840) * (21484922448284174883930168067378800318411527485514757293710085743592606307336105774692922690400206022605307451917565043961092832564739213689902457326403584000000000000000000000 : Int) = (10638012758168791544297034291594659927596878802987147161330399847301063768090914925246994535441663639887646464605892047878042115667708802988318492272254840582552402784190169737 : Int) * 225285740411320269630919599114197929226786858446511221440093468686733607513212644488044061030090864303593828667019126835365468779994039857341031590934909644963840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P07LogY) * q11EdgeS001G000082P07LogP6) / ((1 : Rat) - (q11EdgeS001G000082P07LogY ^ 2))))) + ((q11EdgeS001G000082P07LogUp - q11EdgeS001G000082P07LogDown) / q11EdgeS001G000082P07LogDown)) + ((q11EdgeS001G000082P07LogK : Rat) * L2.hi)) = N3.frac (10638012758168791544297034291594659927596878802987147161330399847301063768090914925246994535441663639887646464605892047878042115667708802988318492272254840582552402784190169737) (21484922448284174883930168067378800318411527485514757293710085743592606307336105774692922690400206022605307451917565043961092832564739213689902457326403584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (21484922448284174883930168067378800318411527485514757293710085743592606307336105774692922690400206022605307451917565043961092832564739213689902457326403584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544410562903 : Int) * 21484922448284174883930168067378800318411527485514757293710085743592606307336105774692922690400206022605307451917565043961092832564739213689902457326403584000000000000000000000 ≤ (10638012758137668584437312398320121690713291715928057577551227446481324918133531101680221450140007753324316510471243829171244886024726099273034457619456164126487126486531734903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4114820508969569602495175015321283906049576621068764749843359036431158118619921416553792845153749177047259115496247877753782681927686279875221416594233247915311583878843465728 rfl
  have hInt115 : (10638012758137668584437312398320121690713291715928057577551227446481324918133531101680221450140007753324316510471243829171244886024726099273034457619456164126487126486531734903 : Int) * 1099511627776 < ((544410562903 : Int)+1) * 21484922448284174883930168067378800318411527485514757293710085743592606307336105774692922690400206022605307451917565043961092832564739213689902457326403584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17370101939314605281434993052057516412361950864445992543866726707161448188716184358139129845246456845558048336421317166207310150637052933814681040732170336084688416121156534271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P07LogY) * q11EdgeS001G000082P07LogP6) / ((1 : Rat) - (q11EdgeS001G000082P07LogY ^ 2))))) + ((q11EdgeS001G000082P07LogK : Rat) * L2.lo))) = N3.frac (544410562903) 1099511627776 := root129_rdn_cert (544410562903 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (21484922448284174883930168067378800318411527485514757293710085743592606307336105774692922690400206022605307451917565043961092832564739213689902457326403584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544410562905 : Int)-1) * 21484922448284174883930168067378800318411527485514757293710085743592606307336105774692922690400206022605307451917565043961092832564739213689902457326403584000000000000000000000 < (10638012758168791544297034291594659927596878802987147161330399847301063768090914925246994535441663639887646464605892047878042115667708802988318492272254840582552402784190169737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16849954317255322211517090638568403097831862093198179607578252960707867891597280889510233978212867536008436095028158474115881747168418857468782703494528554064927965466603814911 rfl
  have hInt119 : (10638012758168791544297034291594659927596878802987147161330399847301063768090914925246994535441663639887646464605892047878042115667708802988318492272254840582552402784190169737 : Int) * 1099511627776 ≤ (544410562905 : Int) * 21484922448284174883930168067378800318411527485514757293710085743592606307336105774692922690400206022605307451917565043961092832564739213689902457326403584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4634968131028852672413077428810397220579665392316577686131832782884738415738824885182688712187338486596871356889406569845211085396320356221119753831875029935072034533396185088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P07LogY) * q11EdgeS001G000082P07LogP6) / ((1 : Rat) - (q11EdgeS001G000082P07LogY ^ 2))))) + ((q11EdgeS001G000082P07LogUp - q11EdgeS001G000082P07LogDown) / q11EdgeS001G000082P07LogDown)) + ((q11EdgeS001G000082P07LogK : Rat) * L2.hi))) = N3.frac (544410562905) 1099511627776 := root129_rup_cert (544410562905 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G000082P07LogPositive.lo = N3.frac (544410562903) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G000082P07LogPositive.hi = N3.frac (544410562905) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544410562903 : Int) * 1099511627776 = (544410562903 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P07LogY) * q11EdgeS001G000082P07LogP6) / ((1 : Rat) - (q11EdgeS001G000082P07LogY ^ 2))))) + ((q11EdgeS001G000082P07LogK : Rat) * L2.lo))) = q11EdgeS001G000082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544410562905 : Int) * 1099511627776 = (544410562905 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G000082P07LogY * q11EdgeS001G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P07LogY) * q11EdgeS001G000082P07LogP6) / ((1 : Rat) - (q11EdgeS001G000082P07LogY ^ 2))))) + ((q11EdgeS001G000082P07LogUp - q11EdgeS001G000082P07LogDown) / q11EdgeS001G000082P07LogDown)) + ((q11EdgeS001G000082P07LogK : Rat) * L2.hi))) = q11EdgeS001G000082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G000082P07LogValue : QI := ⟨((544410562903 : Rat) / 1099511627776), ((544410562905 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G000082P07LogValue_exact : logI q11EdgeS001G000082P07LogArgument = q11EdgeS001G000082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G000082P07LogArgument q11EdgeS001G000082P07LogK q11EdgeS001G000082P07LogPositive q11EdgeS001G000082P07LogValue q11EdgeS001G000082P07LogK_exact q11EdgeS001G000082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P07LogArgument = N3.frac (40134164935260062313802863144890246823529) (24461230666417056799626960882590812890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24461230666417056799626960882590812890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24461230666417056799626960882590812890624 rfl
  have hInt7 : (0 : Int) * 24461230666417056799626960882590812890625 < (40134164935260062313802863144890246823529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40134164935260062313802863144890246823528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G000082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082P07LogPositive.lo = N3.frac (544410562903) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G000082P07LogPositive.hi = N3.frac (544410562905) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G000082P07LogValue.lo = N3.frac (544410562903) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G000082P07LogValue.hi = N3.frac (544410562905) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (544410562903 : Int) * 1099511627776 = (544410562903 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G000082P07LogPositive.lo = q11EdgeS001G000082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (544410562905 : Int) * 1099511627776 = (544410562905 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G000082P07LogPositive.hi = q11EdgeS001G000082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G000082P07AtanMagnitude : Rat := ((200026366570139918227 : Rat) / 11118345740625000000)
def q11EdgeS001G000082P07AtanReduced : Rat := ((11118345740625000000 : Rat) / 200026366570139918227)
def q11EdgeS001G000082P07AtanRatio : Rat := ((11118345740625000000 : Rat) / 200026366570139918227)
def q11EdgeS001G000082P07AtanDown : Rat := ((15278923765 : Rat) / 274877906944)
def q11EdgeS001G000082P07AtanUp : Rat := ((61115695061 : Rat) / 1099511627776)
def q11EdgeS001G000082P07AtanIndex : Nat := 0
theorem q11EdgeS001G000082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G000082P07AtanArgument = q11EdgeS001G000082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G000082P07AtanArgument = N3.frac (200026366570139918227) (11118345740625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11118345740625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11118345740624999999 rfl
  have hInt5 : (0 : Int) * 11118345740625000000 ≤ (200026366570139918227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200026366570139918227 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G000082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G000082P07AtanMagnitude = N3.frac (200026366570139918227) (11118345740625000000) := rfl
  have hInt8 : (11118345740625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11118345740625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200026366570139918227 : Int) * 11118345740625000000 = (200026366570139918227 : Int) * 11118345740625000000 := rfl
  have hBridge11 : q11EdgeS001G000082P07AtanArgument = q11EdgeS001G000082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G000082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G000082P07AtanMagnitude = q11EdgeS001G000082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G000082P07AtanMagnitude = N3.frac (200026366570139918227) (11118345740625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11118345740625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11118345740624999999 rfl
  have hInt5 : (1 : Int) * 11118345740625000000 < (200026366570139918227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188908020829514918226 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G000082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11118345740625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200026366570139918227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200026366570139918227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11118345740625000000 * (200026366570139918227 : Int) = (11118345740625000000 : Int) * 1 * (200026366570139918227 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G000082P07AtanMagnitude) = N3.frac (11118345740625000000) (200026366570139918227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G000082P07AtanReduced = N3.frac (11118345740625000000) (200026366570139918227) := rfl
  have hInt14 : (200026366570139918227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (200026366570139918227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11118345740625000000 : Int) * 200026366570139918227 = (11118345740625000000 : Int) * 200026366570139918227 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G000082P07AtanMagnitude) = q11EdgeS001G000082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G000082P07AtanIndex_exact : atIdx q11EdgeS001G000082P07AtanReduced = q11EdgeS001G000082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G000082P07AtanReduced = N3.frac (11118345740625000000) (200026366570139918227) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (200026366570139918227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200026366570139918226 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11118345740625000000 : Int) * 8 < (1 : Int) * 200026366570139918227 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111079600645139918226 rfl
  have hBridge13 : q11EdgeS001G000082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G000082P07AtanIndex]
theorem q11EdgeS001G000082P07AtanRatio_exact : (q11EdgeS001G000082P07AtanReduced - (q11EdgeS001G000082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G000082P07AtanReduced * ((q11EdgeS001G000082P07AtanIndex : Rat) / 4)) = q11EdgeS001G000082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G000082P07AtanReduced = N3.frac (11118345740625000000) (200026366570139918227) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G000082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G000082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G000082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G000082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (200026366570139918227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200026366570139918227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11118345740625000000 : Int) * 1 - (0 : Int) * 200026366570139918227) * (200026366570139918227 : Int) = (11118345740625000000 : Int) * 200026366570139918227 * 1 := rfl
  have hBridge16 : (q11EdgeS001G000082P07AtanReduced - ((q11EdgeS001G000082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (11118345740625000000) (200026366570139918227) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (200026366570139918227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11118345740625000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 200026366570139918227 * 1 := rfl
  have hBridge22 : (q11EdgeS001G000082P07AtanReduced * ((q11EdgeS001G000082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G000082P07AtanReduced * ((q11EdgeS001G000082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (200026366570139918227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (200026366570139918227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11118345740625000000 : Int) * 1 * (200026366570139918227 : Int) = (11118345740625000000 : Int) * 200026366570139918227 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082P07AtanReduced - ((q11EdgeS001G000082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082P07AtanReduced * ((q11EdgeS001G000082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11118345740625000000) (200026366570139918227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G000082P07AtanRatio = N3.frac (11118345740625000000) (200026366570139918227) := rfl
  have hInt35 : (200026366570139918227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (200026366570139918227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11118345740625000000 : Int) * 200026366570139918227 = (11118345740625000000 : Int) * 200026366570139918227 := rfl
  have hBridge38 : ((q11EdgeS001G000082P07AtanReduced - ((q11EdgeS001G000082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082P07AtanReduced * ((q11EdgeS001G000082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G000082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G000082P07AtanDown_exact : rdn q11EdgeS001G000082P07AtanRatio = q11EdgeS001G000082P07AtanDown := by
  have hBridge1 : q11EdgeS001G000082P07AtanRatio = N3.frac (11118345740625000000) (200026366570139918227) := rfl
  have hInt2 : 0 < (200026366570139918227 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61115695060 : Int) * 200026366570139918227 ≤ (11118345740625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190500697705332141380 rfl
  have hInt4 : (11118345740625000000 : Int) * 1099511627776 < ((61115695060 : Int)+1) * 200026366570139918227 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9525668864807776846 rfl
  have hBridge5 : (rdn q11EdgeS001G000082P07AtanRatio) = N3.frac (61115695060) 1099511627776 := root129_rdn_cert (61115695060 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082P07AtanDown = N3.frac (15278923765) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61115695060 : Int) * 274877906944 = (15278923765 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G000082P07AtanRatio) = q11EdgeS001G000082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G000082P07AtanUp_exact : rup q11EdgeS001G000082P07AtanRatio = q11EdgeS001G000082P07AtanUp := by
  have hBridge1 : q11EdgeS001G000082P07AtanRatio = N3.frac (11118345740625000000) (200026366570139918227) := rfl
  have hInt2 : 0 < (200026366570139918227 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61115695061 : Int)-1) * 200026366570139918227 < (11118345740625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190500697705332141379 rfl
  have hInt4 : (11118345740625000000 : Int) * 1099511627776 ≤ (61115695061 : Int) * 200026366570139918227 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9525668864807776847 rfl
  have hBridge5 : (rup q11EdgeS001G000082P07AtanRatio) = N3.frac (61115695061) 1099511627776 := root129_rup_cert (61115695061 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082P07AtanUp = N3.frac (61115695061) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61115695061 : Int) * 1099511627776 = (61115695061 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G000082P07AtanRatio) = q11EdgeS001G000082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G000082P07AtanH0 : Rat := ((243549294281857566340640464490737217155827182612819910522661633346093391766840381377639711458551043448823208517371999 : Rat) / (99 * 2 ^ 380))
def q11EdgeS001G000082P07AtanH1 : Rat := ((1073565547747622300949780817455253566695473531773579004811177329516100691752284986224765613673 : Rat) / (99 * 2 ^ 304))
def q11EdgeS001G000082P07AtanH2 : Rat := ((42610537784882607883154822812206402870597111901392428491349171678499019 : Rat) / (495 * 2 ^ 228))
def q11EdgeS001G000082P07AtanH3 : Rat := ((563835344011681853070349046936688816148657771279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G000082P07AtanH4 : Rat := ((829035491382307421633471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G000082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082P07AtanP1 : Rat := ((233445511416681775225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G000082P07AtanP2 : Rat := ((54496806800596101057198231754657423800625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G000082P07AtanP3 : Rat := ((12722034934141258117671517416989287401342087255344591464515625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G000082P07AtanP4 : Rat := ((2969901951461497448295170906940774099662768494329453600583920686146128219750390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G000082P07AtanP5 : Rat := ((693310279916330486021630791195561919730194944616623348194500335256429691025119002268796047012197265625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G000082P07AtanP6 : Rat := ((161850172865510565771476208487262419108444381830230919171971231924476243533437798572194088481785153399135773243515869140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G000082P07AtanH6_exact : hsum (-q11EdgeS001G000082P07AtanDown ^ 2) 6 0 = q11EdgeS001G000082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G000082P07AtanDown = N3.frac (15278923765) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15278923765 : Int) * (15278923765 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233445511416681775225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P07AtanDown ^ 2) = (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) := pow_two q11EdgeS001G000082P07AtanDown
  have hBridge8 : (q11EdgeS001G000082P07AtanDown ^ 2) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P07AtanDown ^ 2)) = N3.frac (-233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G000082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G000082P07AtanH5_exact : hsum (-q11EdgeS001G000082P07AtanDown ^ 2) 5 1 = q11EdgeS001G000082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G000082P07AtanDown = N3.frac (15278923765) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15278923765 : Int) * (15278923765 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233445511416681775225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P07AtanDown ^ 2) = (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) := pow_two q11EdgeS001G000082P07AtanDown
  have hBridge8 : (q11EdgeS001G000082P07AtanDown ^ 2) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P07AtanDown ^ 2)) = N3.frac (-233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-233445511416681775225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P07AtanDown ^ 2)) * q11EdgeS001G000082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082P07AtanDown ^ 2)) * q11EdgeS001G000082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082P07AtanDown ^ 2)) * q11EdgeS001G000082P07AtanH6)) = q11EdgeS001G000082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P07AtanDown ^ 2) 5 0 q11EdgeS001G000082P07AtanH6 q11EdgeS001G000082P07AtanH5 q11EdgeS001G000082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7ff0f572143b3c93 : q11EdgeS001G000082P07AtanH4 = N3.frac (829035491382307421633471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G000082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P07AtanH4_exact : hsum (-q11EdgeS001G000082P07AtanDown ^ 2) 4 2 = q11EdgeS001G000082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G000082P07AtanDown = N3.frac (15278923765) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15278923765 : Int) * (15278923765 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233445511416681775225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P07AtanDown ^ 2) = (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) := pow_two q11EdgeS001G000082P07AtanDown
  have hBridge8 : (q11EdgeS001G000082P07AtanDown ^ 2) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P07AtanDown ^ 2)) = N3.frac (-233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P07AtanH4 = N3.frac (829035491382307421633471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7ff0f572143b3c93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-233445511416681775225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-233445511416681775225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P07AtanDown ^ 2)) * q11EdgeS001G000082P07AtanH5) = N3.frac (-233445511416681775225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-233445511416681775225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829035491382307421633471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082P07AtanDown ^ 2)) * q11EdgeS001G000082P07AtanH5)) = N3.frac (829035491382307421633471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829035491382307421633471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829035491382307421633471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082P07AtanDown ^ 2)) * q11EdgeS001G000082P07AtanH5)) = q11EdgeS001G000082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P07AtanDown ^ 2) 4 1 q11EdgeS001G000082P07AtanH5 q11EdgeS001G000082P07AtanH4 q11EdgeS001G000082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_979c2a6fc3a4b524 : q11EdgeS001G000082P07AtanH3 = N3.frac (563835344011681853070349046936688816148657771279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G000082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P07AtanH3_exact : hsum (-q11EdgeS001G000082P07AtanDown ^ 2) 3 3 = q11EdgeS001G000082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G000082P07AtanDown = N3.frac (15278923765) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15278923765 : Int) * (15278923765 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233445511416681775225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P07AtanDown ^ 2) = (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) := pow_two q11EdgeS001G000082P07AtanDown
  have hBridge8 : (q11EdgeS001G000082P07AtanDown ^ 2) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P07AtanDown ^ 2)) = N3.frac (-233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P07AtanH3 = N3.frac (563835344011681853070349046936688816148657771279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_979c2a6fc3a4b524
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P07AtanH4 = N3.frac (829035491382307421633471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7ff0f572143b3c93
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-233445511416681775225 : Int) * (829035491382307421633471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-193534614268322832676028137901608265558555975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P07AtanDown ^ 2)) * q11EdgeS001G000082P07AtanH4) = N3.frac (-193534614268322832676028137901608265558555975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-193534614268322832676028137901608265558555975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563835344011681853070349046936688816148657771279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082P07AtanDown ^ 2)) * q11EdgeS001G000082P07AtanH4)) = N3.frac (563835344011681853070349046936688816148657771279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563835344011681853070349046936688816148657771279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563835344011681853070349046936688816148657771279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082P07AtanDown ^ 2)) * q11EdgeS001G000082P07AtanH4)) = q11EdgeS001G000082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P07AtanDown ^ 2) 3 2 q11EdgeS001G000082P07AtanH4 q11EdgeS001G000082P07AtanH3 q11EdgeS001G000082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f8c9421635f999a8 : q11EdgeS001G000082P07AtanH2 = N3.frac (42610537784882607883154822812206402870597111901392428491349171678499019) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G000082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P07AtanH2_exact : hsum (-q11EdgeS001G000082P07AtanDown ^ 2) 2 4 = q11EdgeS001G000082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G000082P07AtanDown = N3.frac (15278923765) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15278923765 : Int) * (15278923765 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233445511416681775225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P07AtanDown ^ 2) = (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) := pow_two q11EdgeS001G000082P07AtanDown
  have hBridge8 : (q11EdgeS001G000082P07AtanDown ^ 2) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P07AtanDown ^ 2)) = N3.frac (-233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P07AtanH2 = N3.frac (42610537784882607883154822812206402870597111901392428491349171678499019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f8c9421635f999a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P07AtanH3 = N3.frac (563835344011681853070349046936688816148657771279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_979c2a6fc3a4b524
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-233445511416681775225 : Int) * (563835344011681853070349046936688816148657771279 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-18803547176801110319545817126538423288824972782367663743789391251825 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P07AtanDown ^ 2)) * q11EdgeS001G000082P07AtanH3) = N3.frac (-18803547176801110319545817126538423288824972782367663743789391251825) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-18803547176801110319545817126538423288824972782367663743789391251825 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42610537784882607883154822812206402870597111901392428491349171678499019 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082P07AtanDown ^ 2)) * q11EdgeS001G000082P07AtanH3)) = N3.frac (42610537784882607883154822812206402870597111901392428491349171678499019) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42610537784882607883154822812206402870597111901392428491349171678499019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42610537784882607883154822812206402870597111901392428491349171678499019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082P07AtanDown ^ 2)) * q11EdgeS001G000082P07AtanH3)) = q11EdgeS001G000082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P07AtanDown ^ 2) 2 3 q11EdgeS001G000082P07AtanH3 q11EdgeS001G000082P07AtanH2 q11EdgeS001G000082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_414132ffd657a4fe : q11EdgeS001G000082P07AtanH1 = N3.frac (1073565547747622300949780817455253566695473531773579004811177329516100691752284986224765613673) (((99 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G000082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P07AtanH1_exact : hsum (-q11EdgeS001G000082P07AtanDown ^ 2) 1 5 = q11EdgeS001G000082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G000082P07AtanDown = N3.frac (15278923765) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15278923765 : Int) * (15278923765 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233445511416681775225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P07AtanDown ^ 2) = (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) := pow_two q11EdgeS001G000082P07AtanDown
  have hBridge8 : (q11EdgeS001G000082P07AtanDown ^ 2) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P07AtanDown ^ 2)) = N3.frac (-233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P07AtanH1 = N3.frac (1073565547747622300949780817455253566695473531773579004811177329516100691752284986224765613673) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_414132ffd657a4fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P07AtanH2 = N3.frac (42610537784882607883154822812206402870597111901392428491349171678499019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f8c9421635f999a8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-233445511416681775225 : Int) * (42610537784882607883154822812206402870597111901392428491349171678499019 : Int) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (-1989447756986352599958506024898102339701780082035335524704827743012634522756794640068200855 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P07AtanDown ^ 2)) * q11EdgeS001G000082P07AtanH2) = N3.frac (-1989447756986352599958506024898102339701780082035335524704827743012634522756794640068200855) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 304 : Nat) : Int) + (-1989447756986352599958506024898102339701780082035335524704827743012634522756794640068200855 : Int) * 3) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (1073565547747622300949780817455253566695473531773579004811177329516100691752284986224765613673 : Int) * 3 * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082P07AtanDown ^ 2)) * q11EdgeS001G000082P07AtanH2)) = N3.frac (1073565547747622300949780817455253566695473531773579004811177329516100691752284986224765613673) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (1073565547747622300949780817455253566695473531773579004811177329516100691752284986224765613673 : Int) * ((99 * 2 ^ 304 : Nat) : Int) = (1073565547747622300949780817455253566695473531773579004811177329516100691752284986224765613673 : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082P07AtanDown ^ 2)) * q11EdgeS001G000082P07AtanH2)) = q11EdgeS001G000082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P07AtanDown ^ 2) 1 4 q11EdgeS001G000082P07AtanH2 q11EdgeS001G000082P07AtanH1 q11EdgeS001G000082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_47d51851f6ef80c1 : q11EdgeS001G000082P07AtanH0 = N3.frac (243549294281857566340640464490737217155827182612819910522661633346093391766840381377639711458551043448823208517371999) (((99 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G000082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P07AtanH0_exact : hsum (-q11EdgeS001G000082P07AtanDown ^ 2) 0 6 = q11EdgeS001G000082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G000082P07AtanDown = N3.frac (15278923765) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15278923765 : Int) * (15278923765 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233445511416681775225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P07AtanDown ^ 2) = (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) := pow_two q11EdgeS001G000082P07AtanDown
  have hBridge8 : (q11EdgeS001G000082P07AtanDown ^ 2) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P07AtanDown ^ 2)) = N3.frac (-233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P07AtanH0 = N3.frac (243549294281857566340640464490737217155827182612819910522661633346093391766840381377639711458551043448823208517371999) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_47d51851f6ef80c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P07AtanH1 = N3.frac (1073565547747622300949780817455253566695473531773579004811177329516100691752284986224765613673) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_414132ffd657a4fe
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-233445511416681775225 : Int) * (1073565547747622300949780817455253566695473531773579004811177329516100691752284986224765613673 : Int) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (-250619058333273785336096128901393263103704123185040735268432092677011694298609280486060993549372078667802172651425 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P07AtanDown ^ 2)) * q11EdgeS001G000082P07AtanH1) = N3.frac (-250619058333273785336096128901393263103704123185040735268432092677011694298609280486060993549372078667802172651425) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 380 : Nat) : Int) + (-250619058333273785336096128901393263103704123185040735268432092677011694298609280486060993549372078667802172651425 : Int) * 1) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (243549294281857566340640464490737217155827182612819910522661633346093391766840381377639711458551043448823208517371999 : Int) * 1 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082P07AtanDown ^ 2)) * q11EdgeS001G000082P07AtanH1)) = N3.frac (243549294281857566340640464490737217155827182612819910522661633346093391766840381377639711458551043448823208517371999) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (243549294281857566340640464490737217155827182612819910522661633346093391766840381377639711458551043448823208517371999 : Int) * ((99 * 2 ^ 380 : Nat) : Int) = (243549294281857566340640464490737217155827182612819910522661633346093391766840381377639711458551043448823208517371999 : Int) * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082P07AtanDown ^ 2)) * q11EdgeS001G000082P07AtanH1)) = q11EdgeS001G000082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P07AtanDown ^ 2) 0 5 q11EdgeS001G000082P07AtanH1 q11EdgeS001G000082P07AtanH0 q11EdgeS001G000082P07AtanH1_exact hBridge33
theorem q11EdgeS001G000082P07AtanP0_exact : (q11EdgeS001G000082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G000082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G000082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ecc32487d59c7e1e : q11EdgeS001G000082P07AtanP1 = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G000082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P07AtanP1_exact : (q11EdgeS001G000082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G000082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G000082P07AtanP1 = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ecc32487d59c7e1e
  have hBridge2 : q11EdgeS001G000082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082P07AtanDown = N3.frac (15278923765) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15278923765 : Int) * (15278923765 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233445511416681775225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P07AtanDown ^ 2) = (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) := pow_two q11EdgeS001G000082P07AtanDown
  have hBridge10 : (q11EdgeS001G000082P07AtanDown ^ 2) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (233445511416681775225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233445511416681775225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P07AtanP0 * (q11EdgeS001G000082P07AtanDown ^ 2)) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (233445511416681775225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (233445511416681775225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P07AtanP0 * (q11EdgeS001G000082P07AtanDown ^ 2)) = q11EdgeS001G000082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P07AtanDown ^ 2) 0 q11EdgeS001G000082P07AtanP0 q11EdgeS001G000082P07AtanP1 q11EdgeS001G000082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f5433ef28f688c59 : q11EdgeS001G000082P07AtanP2 = N3.frac (54496806800596101057198231754657423800625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G000082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P07AtanP2_exact : (q11EdgeS001G000082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G000082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G000082P07AtanP2 = N3.frac (54496806800596101057198231754657423800625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f5433ef28f688c59
  have hBridge2 : q11EdgeS001G000082P07AtanP1 = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ecc32487d59c7e1e
  have hBridge3 : q11EdgeS001G000082P07AtanDown = N3.frac (15278923765) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15278923765 : Int) * (15278923765 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233445511416681775225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P07AtanDown ^ 2) = (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) := pow_two q11EdgeS001G000082P07AtanDown
  have hBridge10 : (q11EdgeS001G000082P07AtanDown ^ 2) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (233445511416681775225 : Int) * (233445511416681775225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (54496806800596101057198231754657423800625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P07AtanP1 * (q11EdgeS001G000082P07AtanDown ^ 2)) = N3.frac (54496806800596101057198231754657423800625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54496806800596101057198231754657423800625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (54496806800596101057198231754657423800625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P07AtanP1 * (q11EdgeS001G000082P07AtanDown ^ 2)) = q11EdgeS001G000082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P07AtanDown ^ 2) 1 q11EdgeS001G000082P07AtanP1 q11EdgeS001G000082P07AtanP2 q11EdgeS001G000082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_096dc20613dc29fb : q11EdgeS001G000082P07AtanP3 = N3.frac (12722034934141258117671517416989287401342087255344591464515625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G000082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P07AtanP3_exact : (q11EdgeS001G000082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G000082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G000082P07AtanP3 = N3.frac (12722034934141258117671517416989287401342087255344591464515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_096dc20613dc29fb
  have hBridge2 : q11EdgeS001G000082P07AtanP2 = N3.frac (54496806800596101057198231754657423800625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f5433ef28f688c59
  have hBridge3 : q11EdgeS001G000082P07AtanDown = N3.frac (15278923765) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15278923765 : Int) * (15278923765 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233445511416681775225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P07AtanDown ^ 2) = (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) := pow_two q11EdgeS001G000082P07AtanDown
  have hBridge10 : (q11EdgeS001G000082P07AtanDown ^ 2) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54496806800596101057198231754657423800625 : Int) * (233445511416681775225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (12722034934141258117671517416989287401342087255344591464515625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P07AtanP2 * (q11EdgeS001G000082P07AtanDown ^ 2)) = N3.frac (12722034934141258117671517416989287401342087255344591464515625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12722034934141258117671517416989287401342087255344591464515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (12722034934141258117671517416989287401342087255344591464515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P07AtanP2 * (q11EdgeS001G000082P07AtanDown ^ 2)) = q11EdgeS001G000082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P07AtanDown ^ 2) 2 q11EdgeS001G000082P07AtanP2 q11EdgeS001G000082P07AtanP3 q11EdgeS001G000082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e4c197956fbc2f77 : q11EdgeS001G000082P07AtanP4 = N3.frac (2969901951461497448295170906940774099662768494329453600583920686146128219750390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G000082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P07AtanP4_exact : (q11EdgeS001G000082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G000082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G000082P07AtanP4 = N3.frac (2969901951461497448295170906940774099662768494329453600583920686146128219750390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e4c197956fbc2f77
  have hBridge2 : q11EdgeS001G000082P07AtanP3 = N3.frac (12722034934141258117671517416989287401342087255344591464515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_096dc20613dc29fb
  have hBridge3 : q11EdgeS001G000082P07AtanDown = N3.frac (15278923765) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15278923765 : Int) * (15278923765 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233445511416681775225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P07AtanDown ^ 2) = (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) := pow_two q11EdgeS001G000082P07AtanDown
  have hBridge10 : (q11EdgeS001G000082P07AtanDown ^ 2) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12722034934141258117671517416989287401342087255344591464515625 : Int) * (233445511416681775225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2969901951461497448295170906940774099662768494329453600583920686146128219750390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P07AtanP3 * (q11EdgeS001G000082P07AtanDown ^ 2)) = N3.frac (2969901951461497448295170906940774099662768494329453600583920686146128219750390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2969901951461497448295170906940774099662768494329453600583920686146128219750390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2969901951461497448295170906940774099662768494329453600583920686146128219750390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P07AtanP3 * (q11EdgeS001G000082P07AtanDown ^ 2)) = q11EdgeS001G000082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P07AtanDown ^ 2) 3 q11EdgeS001G000082P07AtanP3 q11EdgeS001G000082P07AtanP4 q11EdgeS001G000082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6fcaf0d98aceeb11 : q11EdgeS001G000082P07AtanP5 = N3.frac (693310279916330486021630791195561919730194944616623348194500335256429691025119002268796047012197265625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G000082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P07AtanP5_exact : (q11EdgeS001G000082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G000082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G000082P07AtanP5 = N3.frac (693310279916330486021630791195561919730194944616623348194500335256429691025119002268796047012197265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6fcaf0d98aceeb11
  have hBridge2 : q11EdgeS001G000082P07AtanP4 = N3.frac (2969901951461497448295170906940774099662768494329453600583920686146128219750390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e4c197956fbc2f77
  have hBridge3 : q11EdgeS001G000082P07AtanDown = N3.frac (15278923765) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15278923765 : Int) * (15278923765 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233445511416681775225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P07AtanDown ^ 2) = (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) := pow_two q11EdgeS001G000082P07AtanDown
  have hBridge10 : (q11EdgeS001G000082P07AtanDown ^ 2) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2969901951461497448295170906940774099662768494329453600583920686146128219750390625 : Int) * (233445511416681775225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (693310279916330486021630791195561919730194944616623348194500335256429691025119002268796047012197265625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P07AtanP4 * (q11EdgeS001G000082P07AtanDown ^ 2)) = N3.frac (693310279916330486021630791195561919730194944616623348194500335256429691025119002268796047012197265625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (693310279916330486021630791195561919730194944616623348194500335256429691025119002268796047012197265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (693310279916330486021630791195561919730194944616623348194500335256429691025119002268796047012197265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P07AtanP4 * (q11EdgeS001G000082P07AtanDown ^ 2)) = q11EdgeS001G000082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P07AtanDown ^ 2) 4 q11EdgeS001G000082P07AtanP4 q11EdgeS001G000082P07AtanP5 q11EdgeS001G000082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d0d71253324fa34a : q11EdgeS001G000082P07AtanP6 = N3.frac (161850172865510565771476208487262419108444381830230919171971231924476243533437798572194088481785153399135773243515869140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G000082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P07AtanP6_exact : (q11EdgeS001G000082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G000082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G000082P07AtanP6 = N3.frac (161850172865510565771476208487262419108444381830230919171971231924476243533437798572194088481785153399135773243515869140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d0d71253324fa34a
  have hBridge2 : q11EdgeS001G000082P07AtanP5 = N3.frac (693310279916330486021630791195561919730194944616623348194500335256429691025119002268796047012197265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6fcaf0d98aceeb11
  have hBridge3 : q11EdgeS001G000082P07AtanDown = N3.frac (15278923765) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15278923765 : Int) * (15278923765 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233445511416681775225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P07AtanDown ^ 2) = (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanDown) := pow_two q11EdgeS001G000082P07AtanDown
  have hBridge10 : (q11EdgeS001G000082P07AtanDown ^ 2) = N3.frac (233445511416681775225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (693310279916330486021630791195561919730194944616623348194500335256429691025119002268796047012197265625 : Int) * (233445511416681775225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (161850172865510565771476208487262419108444381830230919171971231924476243533437798572194088481785153399135773243515869140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P07AtanP5 * (q11EdgeS001G000082P07AtanDown ^ 2)) = N3.frac (161850172865510565771476208487262419108444381830230919171971231924476243533437798572194088481785153399135773243515869140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161850172865510565771476208487262419108444381830230919171971231924476243533437798572194088481785153399135773243515869140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (161850172865510565771476208487262419108444381830230919171971231924476243533437798572194088481785153399135773243515869140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P07AtanP5 * (q11EdgeS001G000082P07AtanDown ^ 2)) = q11EdgeS001G000082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P07AtanDown ^ 2) 5 q11EdgeS001G000082P07AtanP5 q11EdgeS001G000082P07AtanP6 q11EdgeS001G000082P07AtanP5_exact hBridge19
def q11EdgeS001G000082P07AtanSeries : QI := ⟨((3655128605715742910227784092775732662900391076099074462924596052916684884840097467349579398862325960805869235849523874525311944218325875451391019409105 : Rat) / (1287 * 2 ^ 494)), ((3655128605775611651904062248849590746740383629234153265787082656782529171702433078979842734202987510558967199195902840961743938619492796648773763113263 : Rat) / (1287 * 2 ^ 494))⟩
def q11EdgeS001G000082P07AtanShifted : QI := ⟨((3655128605715742910227784092775732662900391076099074462924596052916684884840097467349579398862325960805869235849523874525311944218325875451391019409105 : Rat) / (1287 * 2 ^ 494)), ((3655128605775611651904062248849590746740383629234153265787082656782529171702433078979842734202987510558967199195902840961743938619492796648773763113263 : Rat) / (1287 * 2 ^ 494))⟩
def q11EdgeS001G000082P07AtanPositive : QI := ⟨((9512315550347208942663013374857855749836813927115489851726581288896854698540209294607435454316828144074111399215447416490656381508693400858886943987967300476127403009 : Rat) / (122737884521484375 * 2 ^ 494)), ((9512315550352918470823624275007407663425001620323544519330123548550812119544257968562094371567560357250707731852348328869679223340788088102552413638800437070867211263 : Rat) / (122737884521484375 * 2 ^ 494))⟩
def q11EdgeS001G000082P07AtanValue : QI := ⟨((833027978117 : Rat) / 549755813888), ((416513989059 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_478cd7f7ed343a98 : q11EdgeS001G000082P07AtanSeries.lo = N3.frac (3655128605715742910227784092775732662900391076099074462924596052916684884840097467349579398862325960805869235849523874525311944218325875451391019409105) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G000082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_187c1ea0239f02ce : q11EdgeS001G000082P07AtanSeries.hi = N3.frac (3655128605775611651904062248849590746740383629234153265787082656782529171702433078979842734202987510558967199195902840961743938619492796648773763113263) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G000082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P07AtanSeries_exact : atser q11EdgeS001G000082P07AtanRatio = q11EdgeS001G000082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G000082P07AtanRatio q11EdgeS001G000082P07AtanDown q11EdgeS001G000082P07AtanUp q11EdgeS001G000082P07AtanH0 q11EdgeS001G000082P07AtanP6 q11EdgeS001G000082P07AtanSeries
    q11EdgeS001G000082P07AtanDown_exact q11EdgeS001G000082P07AtanUp_exact q11EdgeS001G000082P07AtanH0_exact q11EdgeS001G000082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P07AtanDown = N3.frac (15278923765) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G000082P07AtanUp = N3.frac (61115695061) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G000082P07AtanH0 = N3.frac (243549294281857566340640464490737217155827182612819910522661633346093391766840381377639711458551043448823208517371999) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_47d51851f6ef80c1
  have hBridge7 : q11EdgeS001G000082P07AtanP6 = N3.frac (161850172865510565771476208487262419108444381830230919171971231924476243533437798572194088481785153399135773243515869140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d0d71253324fa34a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (15278923765 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15278923765 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G000082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (15278923765 : Int) * (243549294281857566340640464490737217155827182612819910522661633346093391766840381377639711458551043448823208517371999 : Int) * (((99 * 2 ^ 418 : Nat) : Int) : Int) = (3721171100352052178707075678228163489572133648656008924549868400785342793375832841992482827011798350215772481899625450866656235 : Int) * 274877906944 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanH0) = N3.frac (3721171100352052178707075678228163489572133648656008924549868400785342793375832841992482827011798350215772481899625450866656235) (((99 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15278923765 : Int) * (161850172865510565771476208487262419108444381830230919171971231924476243533437798572194088481785153399135773243515869140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2472896452564207532224403400988128475107400977726649386374425377347206762500970352753979326696859949894226096272005745167325439453125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanP6) = N3.frac (2472896452564207532224403400988128475107400977726649386374425377347206762500970352753979326696859949894226096272005745167325439453125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2472896452564207532224403400988128475107400977726649386374425377347206762500970352753979326696859949894226096272005745167325439453125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2472896452564207532224403400988128475107400977726649386374425377347206762500970352753979326696859949894226096272005745167325439453125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanP6) / (13 : Rat)) = N3.frac (2472896452564207532224403400988128475107400977726649386374425377347206762500970352753979326696859949894226096272005745167325439453125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((3721171100352052178707075678228163489572133648656008924549868400785342793375832841992482827011798350215772481899625450866656235 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2472896452564207532224403400988128475107400977726649386374425377347206762500970352753979326696859949894226096272005745167325439453125 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (3655128605715742910227784092775732662900391076099074462924596052916684884840097467349579398862325960805869235849523874525311944218325875451391019409105 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanH0) - ((q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanP6) / (13 : Rat))) = N3.frac (3655128605715742910227784092775732662900391076099074462924596052916684884840097467349579398862325960805869235849523874525311944218325875451391019409105) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((3721171100352052178707075678228163489572133648656008924549868400785342793375832841992482827011798350215772481899625450866656235 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2472896452564207532224403400988128475107400977726649386374425377347206762500970352753979326696859949894226096272005745167325439453125 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (3655128605715743399861281700488824043332264471748512534189989642793263386976322182096518374054455806093775921827793953582079006075463418581828031127855 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanH0) + ((q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanP6) / (13 : Rat))) = N3.frac (3655128605715743399861281700488824043332264471748512534189989642793263386976322182096518374054455806093775921827793953582079006075463418581828031127855) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((61115695061 : Int) * 274877906944 - (15278923765 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G000082P07AtanUp - q11EdgeS001G000082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((3655128605715743399861281700488824043332264471748512534189989642793263386976322182096518374054455806093775921827793953582079006075463418581828031127855 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 494 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (3655128605775611651904062248849590746740383629234153265787082656782529171702433078979842734202987510558967199195902840961743938619492796648773763113263 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanH0) + ((q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G000082P07AtanUp - q11EdgeS001G000082P07AtanDown)) = N3.frac (3655128605775611651904062248849590746740383629234153265787082656782529171702433078979842734202987510558967199195902840961743938619492796648773763113263) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G000082P07AtanSeries.lo = N3.frac (3655128605715742910227784092775732662900391076099074462924596052916684884840097467349579398862325960805869235849523874525311944218325875451391019409105) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_478cd7f7ed343a98
  have hBridge52 : q11EdgeS001G000082P07AtanSeries.hi = N3.frac (3655128605775611651904062248849590746740383629234153265787082656782529171702433078979842734202987510558967199195902840961743938619492796648773763113263) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_187c1ea0239f02ce
  have hInt53 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (3655128605715742910227784092775732662900391076099074462924596052916684884840097467349579398862325960805869235849523874525311944218325875451391019409105 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (3655128605715742910227784092775732662900391076099074462924596052916684884840097467349579398862325960805869235849523874525311944218325875451391019409105 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanH0) - ((q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanP6) / (13 : Rat))) = q11EdgeS001G000082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (3655128605775611651904062248849590746740383629234153265787082656782529171702433078979842734202987510558967199195902840961743938619492796648773763113263 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (3655128605775611651904062248849590746740383629234153265787082656782529171702433078979842734202987510558967199195902840961743938619492796648773763113263 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanH0) + ((q11EdgeS001G000082P07AtanDown * q11EdgeS001G000082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G000082P07AtanUp - q11EdgeS001G000082P07AtanDown)) = q11EdgeS001G000082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b1b14b7ea2192893 : q11EdgeS001G000082P07AtanShifted.lo = N3.frac (3655128605715742910227784092775732662900391076099074462924596052916684884840097467349579398862325960805869235849523874525311944218325875451391019409105) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G000082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a83f95f13023c04c : q11EdgeS001G000082P07AtanShifted.hi = N3.frac (3655128605775611651904062248849590746740383629234153265787082656782529171702433078979842734202987510558967199195902840961743938619492796648773763113263) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G000082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P07AtanShifted_exact : atanS q11EdgeS001G000082P07AtanReduced = q11EdgeS001G000082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G000082P07AtanReduced q11EdgeS001G000082P07AtanRatio q11EdgeS001G000082P07AtanIndex q11EdgeS001G000082P07AtanSeries q11EdgeS001G000082P07AtanShifted
    q11EdgeS001G000082P07AtanIndex_exact q11EdgeS001G000082P07AtanRatio_exact q11EdgeS001G000082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P07AtanSeries.lo = N3.frac (3655128605715742910227784092775732662900391076099074462924596052916684884840097467349579398862325960805869235849523874525311944218325875451391019409105) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_478cd7f7ed343a98
  have hBridge5 : q11EdgeS001G000082P07AtanSeries.hi = N3.frac (3655128605775611651904062248849590746740383629234153265787082656782529171702433078979842734202987510558967199195902840961743938619492796648773763113263) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_187c1ea0239f02ce
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (3655128605715742910227784092775732662900391076099074462924596052916684884840097467349579398862325960805869235849523874525311944218325875451391019409105 : Int) * 1) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (3655128605715742910227784092775732662900391076099074462924596052916684884840097467349579398862325960805869235849523874525311944218325875451391019409105 : Int) * 1 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G000082P07AtanSeries.lo) = N3.frac (3655128605715742910227784092775732662900391076099074462924596052916684884840097467349579398862325960805869235849523874525311944218325875451391019409105) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (3655128605775611651904062248849590746740383629234153265787082656782529171702433078979842734202987510558967199195902840961743938619492796648773763113263 : Int) * 1) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (3655128605775611651904062248849590746740383629234153265787082656782529171702433078979842734202987510558967199195902840961743938619492796648773763113263 : Int) * 1 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G000082P07AtanSeries.hi) = N3.frac (3655128605775611651904062248849590746740383629234153265787082656782529171702433078979842734202987510558967199195902840961743938619492796648773763113263) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G000082P07AtanShifted.lo = N3.frac (3655128605715742910227784092775732662900391076099074462924596052916684884840097467349579398862325960805869235849523874525311944218325875451391019409105) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b1b14b7ea2192893
  have hBridge17 : q11EdgeS001G000082P07AtanShifted.hi = N3.frac (3655128605775611651904062248849590746740383629234153265787082656782529171702433078979842734202987510558967199195902840961743938619492796648773763113263) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a83f95f13023c04c
  have hInt18 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (3655128605715742910227784092775732662900391076099074462924596052916684884840097467349579398862325960805869235849523874525311944218325875451391019409105 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (3655128605715742910227784092775732662900391076099074462924596052916684884840097467349579398862325960805869235849523874525311944218325875451391019409105 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G000082P07AtanSeries.lo) = q11EdgeS001G000082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (3655128605775611651904062248849590746740383629234153265787082656782529171702433078979842734202987510558967199195902840961743938619492796648773763113263 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (3655128605775611651904062248849590746740383629234153265787082656782529171702433078979842734202987510558967199195902840961743938619492796648773763113263 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G000082P07AtanSeries.hi) = q11EdgeS001G000082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G000082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_015426eab14a8f72 : q11EdgeS001G000082P07AtanPositive.lo = N3.frac (9512315550347208942663013374857855749836813927115489851726581288896854698540209294607435454316828144074111399215447416490656381508693400858886943987967300476127403009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G000082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe86699386a8cf6e : q11EdgeS001G000082P07AtanPositive.hi = N3.frac (9512315550352918470823624275007407663425001620323544519330123548550812119544257968562094371567560357250707731852348328869679223340788088102552413638800437070867211263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G000082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P07AtanPositive_exact : atanP q11EdgeS001G000082P07AtanMagnitude = q11EdgeS001G000082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G000082P07AtanMagnitude q11EdgeS001G000082P07AtanReduced q11EdgeS001G000082P07AtanShifted q11EdgeS001G000082P07AtanPositive
    q11EdgeS001G000082P07AtanReduced_exact q11EdgeS001G000082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P07AtanMagnitude = N3.frac (200026366570139918227) (11118345740625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11118345740625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11118345740624999999 rfl
  have hInt7 : (1 : Int) * 11118345740625000000 < (200026366570139918227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188908020829514918226 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G000082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G000082P07AtanShifted.lo = N3.frac (3655128605715742910227784092775732662900391076099074462924596052916684884840097467349579398862325960805869235849523874525311944218325875451391019409105) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b1b14b7ea2192893
  have hBridge24 : q11EdgeS001G000082P07AtanShifted.hi = N3.frac (3655128605775611651904062248849590746740383629234153265787082656782529171702433078979842734202987510558967199195902840961743938619492796648773763113263) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a83f95f13023c04c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) - (3655128605775611651904062248849590746740383629234153265787082656782529171702433078979842734202987510558967199195902840961743938619492796648773763113263 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9512315550347208942663013374857855749836813927115489851726581288896854698540209294607435454316828144074111399215447416490656381508693400858886943987967300476127403009 : Int) * 100000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082P07AtanShifted.hi) = N3.frac (9512315550347208942663013374857855749836813927115489851726581288896854698540209294607435454316828144074111399215447416490656381508693400858886943987967300476127403009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) - (3655128605715742910227784092775732662900391076099074462924596052916684884840097467349579398862325960805869235849523874525311944218325875451391019409105 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9512315550352918470823624275007407663425001620323544519330123548550812119544257968562094371567560357250707731852348328869679223340788088102552413638800437070867211263 : Int) * 200000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082P07AtanShifted.lo) = N3.frac (9512315550352918470823624275007407663425001620323544519330123548550812119544257968562094371567560357250707731852348328869679223340788088102552413638800437070867211263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G000082P07AtanPositive.lo = N3.frac (9512315550347208942663013374857855749836813927115489851726581288896854698540209294607435454316828144074111399215447416490656381508693400858886943987967300476127403009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_015426eab14a8f72
  have hBridge46 : q11EdgeS001G000082P07AtanPositive.hi = N3.frac (9512315550352918470823624275007407663425001620323544519330123548550812119544257968562094371567560357250707731852348328869679223340788088102552413638800437070867211263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fe86699386a8cf6e
  have hInt47 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (9512315550347208942663013374857855749836813927115489851726581288896854698540209294607435454316828144074111399215447416490656381508693400858886943987967300476127403009 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9512315550347208942663013374857855749836813927115489851726581288896854698540209294607435454316828144074111399215447416490656381508693400858886943987967300476127403009 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082P07AtanShifted.hi) = q11EdgeS001G000082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (9512315550352918470823624275007407663425001620323544519330123548550812119544257968562094371567560357250707731852348328869679223340788088102552413638800437070867211263 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9512315550352918470823624275007407663425001620323544519330123548550812119544257968562094371567560357250707731852348328869679223340788088102552413638800437070867211263 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082P07AtanShifted.lo) = q11EdgeS001G000082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G000082P07AtanValue_exact : atanI q11EdgeS001G000082P07AtanArgument = q11EdgeS001G000082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G000082P07AtanArgument q11EdgeS001G000082P07AtanMagnitude q11EdgeS001G000082P07AtanPositive q11EdgeS001G000082P07AtanValue
    q11EdgeS001G000082P07AtanMagnitude_exact q11EdgeS001G000082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P07AtanArgument = N3.frac (200026366570139918227) (11118345740625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11118345740625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11118345740624999999 rfl
  have hInt7 : (0 : Int) * 11118345740625000000 ≤ (200026366570139918227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200026366570139918227 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G000082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082P07AtanPositive.lo = N3.frac (9512315550347208942663013374857855749836813927115489851726581288896854698540209294607435454316828144074111399215447416490656381508693400858886943987967300476127403009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_015426eab14a8f72
  have hBridge10 : q11EdgeS001G000082P07AtanPositive.hi = N3.frac (9512315550352918470823624275007407663425001620323544519330123548550812119544257968562094371567560357250707731852348328869679223340788088102552413638800437070867211263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fe86699386a8cf6e
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1666055956234 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) ≤ (9512315550347208942663013374857855749836813927115489851726581288896854698540209294607435454316828144074111399215447416490656381508693400858886943987967300476127403009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1665061848986982237882791834970939637511427835892442849502930287003994630355286557938962584408336983748363501551566324238274449226081203157309916767340711185150377984 rfl
  have hInt13 : (9512315550347208942663013374857855749836813927115489851726581288896854698540209294607435454316828144074111399215447416490656381508693400858886943987967300476127403009 : Int) * 1099511627776 < ((1666055956234 : Int)+1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4612579376414083389911138844316255730454893741622897574177905661492651350677585868771715469720903902005850967750387306490540464366487583075807984032659288814849622015 rfl
  have hBridge14 : (rdn q11EdgeS001G000082P07AtanPositive.lo) = N3.frac (1666055956234) 1099511627776 := root129_rdn_cert (1666055956234 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1666055956236 : Int)-1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) < (9512315550352918470823624275007407663425001620323544519330123548550812119544257968562094371567560357250707731852348328869679223340788088102552413638800437070867211263 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1665113225292118600091287502047687754543793269542465361550068786863838435543735456454546967957565542865025566128566192601275186677755697515260387809460923726810841087 rfl
  have hInt17 : (9512315550352918470823624275007407663425001620323544519330123548550812119544257968562094371567560357250707731852348328869679223340788088102552413638800437070867211263 : Int) * 1099511627776 ≤ (1666055956236 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4612528000108947027702643177239507613422528307972875062130767161632807545489136970256131086171675342889188903173387438127539726914813088717857512990539076273189158912 rfl
  have hBridge18 : (rup q11EdgeS001G000082P07AtanPositive.hi) = N3.frac (1666055956236) 1099511627776 := root129_rup_cert (1666055956236 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G000082P07AtanValue.lo = N3.frac (833027978117) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G000082P07AtanValue.hi = N3.frac (416513989059) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1666055956234 : Int) * 549755813888 = (833027978117 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G000082P07AtanPositive.lo) = q11EdgeS001G000082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1666055956236 : Int) * 274877906944 = (416513989059 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G000082P07AtanPositive.hi) = q11EdgeS001G000082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G000082P07 : EV := ⟨⟨((-469816123043 : Rat) / 549755813888), ((-234908061521 : Rat) / 274877906944)⟩, ⟨((544410562903 : Rat) / 2199023255552), ((544410562905 : Rat) / 2199023255552)⟩, ⟨((833027978117 : Rat) / 549755813888), ((416513989059 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G000082P07AtU_exact : edge q11EdgeS001G000082P07U q11EdgeS001G000082Y = q11EdgeS001G000082P07 := by
  refine q11Edge082_exact q11EdgeS001G000082P07U q11EdgeS001G000082Y q11EdgeS001G000082P07LogArgument q11EdgeS001G000082P07AtanArgument q11EdgeS001G000082P07LogValue q11EdgeS001G000082P07AtanValue q11EdgeS001G000082P07
    q11EdgeS001G000082P07LogArgument_exact q11EdgeS001G000082P07AtanArgument_exact q11EdgeS001G000082P07LogValue_exact q11EdgeS001G000082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P07U = N3.frac (200026366570139918227) (156400865299451130625) := rfl
  have hBridge5 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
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
  have hInt17 : 0 < (156400865299451130625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156400865299451130624 rfl
  have hInt18 : (0 : Int) * 156400865299451130625 ≤ (200026366570139918227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200026366570139918227 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G000082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250241384479121809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250241384479121808 rfl
  have hInt22 : (0 : Int) * 250241384479121809 ≤ (17789353185000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17789353185000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G000082P07LogValue.lo = N3.frac (544410562903) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G000082P07LogValue.hi = N3.frac (544410562905) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (544410562903 : Int) * (2199023255552 : Int) = (544410562903 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P07LogValue.lo) = N3.frac (544410562903) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (544410562905 : Int) * (2199023255552 : Int) = (544410562905 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P07LogValue.hi) = N3.frac (544410562905) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G000082P07AtanValue.lo = N3.frac (833027978117) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G000082P07AtanValue.hi = N3.frac (416513989059) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((544410562903 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654612692649 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1654612692649) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156400865299451130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343929139981948852625714708480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (200026366570139918227 : Int) * (-1654612692649 : Int) * (343929139981948852625714708480000 : Int) = (-330966164991415128818257144013323 : Int) * 156400865299451130625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P07LogValue.lo) - (1 : Rat))) = N3.frac (-330966164991415128818257144013323) (343929139981948852625714708480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17789353185000000 : Int) * (833027978117 : Int) * (2149557124887180328910716928 : Int) = (231547326807965066447578125 : Int) * 250241384479121809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G000082Y * q11EdgeS001G000082P07AtanValue.lo) = N3.frac (231547326807965066447578125) (2149557124887180328910716928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343929139981948852625714708480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343929139981948852625714708480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-330966164991415128818257144013323 : Int) * 2149557124887180328910716928 + (231547326807965066447578125 : Int) * 343929139981948852625714708480000) * (343929139981948852625714708480000 : Int) = (-293918592702140718186644644013323 : Int) * 343929139981948852625714708480000 * 2149557124887180328910716928 := rfl
  have hBridge57 : ((q11EdgeS001G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P07AtanValue.lo)) = N3.frac (-293918592702140718186644644013323) (343929139981948852625714708480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((544410562905 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654612692647 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1654612692647) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156400865299451130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343929139981948852625714708480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (200026366570139918227 : Int) * (-1654612692647 : Int) * (343929139981948852625714708480000 : Int) = (-330966164991015076085116864176869 : Int) * 156400865299451130625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P07LogValue.hi) - (1 : Rat))) = N3.frac (-330966164991015076085116864176869) (343929139981948852625714708480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074778562443590164455358464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (17789353185000000 : Int) * (416513989059 : Int) * (1074778562443590164455358464 : Int) = (115773663404121512545546875 : Int) * 250241384479121809 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G000082Y * q11EdgeS001G000082P07AtanValue.hi) = N3.frac (115773663404121512545546875) (1074778562443590164455358464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343929139981948852625714708480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074778562443590164455358464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343929139981948852625714708480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-330966164991015076085116864176869 : Int) * 1074778562443590164455358464 + (115773663404121512545546875 : Int) * 343929139981948852625714708480000) * (343929139981948852625714708480000 : Int) = (-293918592701696192070541864176869 : Int) * 343929139981948852625714708480000 * 1074778562443590164455358464 := rfl
  have hBridge77 : ((q11EdgeS001G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P07AtanValue.hi)) = N3.frac (-293918592701696192070541864176869) (343929139981948852625714708480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343929139981948852625714708480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-939632246086 : Int) * 343929139981948852625714708480000 ≤ (-293918592702140718186644644013323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103010515063570687348285848420352 rfl
  have hInt80 : (-293918592702140718186644644013323 : Int) * 1099511627776 < ((-939632246086 : Int)+1) * 343929139981948852625714708480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240918624918378165277428860059647 rfl
  have hBridge81 : (rdn ((q11EdgeS001G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P07AtanValue.lo))) = N3.frac (-939632246086) 1099511627776 := root129_rdn_cert (-939632246086 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343929139981948852625714708480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-939632246084 : Int)-1) * 343929139981948852625714708480000 < (-293918592701696192070541864176869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247843008586732458020659743686655 rfl
  have hInt84 : (-293918592701696192070541864176869 : Int) * 1099511627776 ≤ (-939632246084 : Int) * 343929139981948852625714708480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96086131395216394605054964793344 rfl
  have hBridge85 : (rup ((q11EdgeS001G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P07AtanValue.hi))) = N3.frac (-939632246084) 1099511627776 := root129_rup_cert (-939632246084 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G000082P07.g.lo = N3.frac (-469816123043) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-939632246086 : Int) * 549755813888 = (-469816123043 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P07AtanValue.lo))) = q11EdgeS001G000082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G000082P07.g.hi = N3.frac (-234908061521) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-939632246084 : Int) * 274877906944 = (-234908061521 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P07AtanValue.hi))) = q11EdgeS001G000082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G000082P07.l.lo = N3.frac (544410562903) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (544410562903 : Int) * 2199023255552 = (544410562903 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P07LogValue.lo) = q11EdgeS001G000082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G000082P07.l.hi = N3.frac (544410562905) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (544410562905 : Int) * 2199023255552 = (544410562905 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P07LogValue.hi) = q11EdgeS001G000082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G000082P07.a.lo = N3.frac (833027978117) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (833027978117 : Int) * 549755813888 = (833027978117 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G000082P07AtanValue.lo = q11EdgeS001G000082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G000082P07.a.hi = N3.frac (416513989059) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (416513989059 : Int) * 274877906944 = (416513989059 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G000082P07AtanValue.hi = q11EdgeS001G000082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G000082P07_exact : edge (q11EdgeS001G000082X - pinnedEdge 7) q11EdgeS001G000082Y = q11EdgeS001G000082P07 := by
  rw [q11EdgeS001G000082P07U_exact]
  exact q11EdgeS001G000082P07AtU_exact

end Li2Lean.P0.Q11Data
end
