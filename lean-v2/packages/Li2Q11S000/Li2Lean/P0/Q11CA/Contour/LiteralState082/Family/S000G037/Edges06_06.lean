/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G037.Coordinates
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
def q11EdgeS000G037082P06U : Rat := ((1756809949656135136881 : Rat) / 1251034646447456845000)
def q11EdgeS000G037082P06LogArgument : Rat := ((3093163436004677625233173575987848606408161 : Rat) / 1565087686611913347569921368137354025000000)
def q11EdgeS000G037082P06AtanArgument : Rat := ((1756809949656135136881 : Rat) / 82354336825000000000)
theorem q11EdgeS000G037082P06U_exact : q11EdgeS000G037082X - pinnedEdge 6 = q11EdgeS000G037082P06U := by
  have hBridge1 : q11EdgeS000G037082X = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007844596103591981881 : Int) * 32 - (32 : Int) * 1251034646447456845000) * (1251034646447456845000 : Int) = (1756809949656135136881 : Int) * 1251034646447456845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G037082X - pinnedEdge 6) = N3.frac (1756809949656135136881) (1251034646447456845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G037082P06U = N3.frac (1756809949656135136881) (1251034646447456845000) := rfl
  have hInt9 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1756809949656135136881 : Int) * 1251034646447456845000 = (1756809949656135136881 : Int) * 1251034646447456845000 := rfl
  have hBridge12 : (q11EdgeS000G037082X - pinnedEdge 6) = q11EdgeS000G037082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G037082P06LogArgument_exact : q11EdgeS000G037082P06U ^ 2 + q11EdgeS000G037082Y ^ 2 = q11EdgeS000G037082P06LogArgument := by
  have hBridge1 : q11EdgeS000G037082P06U = N3.frac (1756809949656135136881) (1251034646447456845000) := rfl
  have hInt2 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1756809949656135136881 : Int) * (1756809949656135136881 : Int) * (1565087686611913347569921368137354025000000 : Int) = (3086381199210792074152548575987848606408161 : Int) * 1251034646447456845000 * 1251034646447456845000 := rfl
  have hBridge6 : (q11EdgeS000G037082P06U * q11EdgeS000G037082P06U) = N3.frac (3086381199210792074152548575987848606408161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P06U ^ 2) = (q11EdgeS000G037082P06U * q11EdgeS000G037082P06U) := pow_two q11EdgeS000G037082P06U
  have hBridge8 : (q11EdgeS000G037082P06U ^ 2) = N3.frac (3086381199210792074152548575987848606408161) (1565087686611913347569921368137354025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt10 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16470867365000000 : Int) * (16470867365000000 : Int) * (62603507464476533902796854725494161 : Int) = (271289471755422043225000000000000 : Int) * 250206929289491369 * 250206929289491369 := rfl
  have hBridge14 : (q11EdgeS000G037082Y * q11EdgeS000G037082Y) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G037082Y ^ 2) = (q11EdgeS000G037082Y * q11EdgeS000G037082Y) := pow_two q11EdgeS000G037082Y
  have hBridge16 : (q11EdgeS000G037082Y ^ 2) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := hBridge15.trans hBridge14
  have hInt17 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3086381199210792074152548575987848606408161 : Int) * 62603507464476533902796854725494161 + (271289471755422043225000000000000 : Int) * 1565087686611913347569921368137354025000000) * (1565087686611913347569921368137354025000000 : Int) = (3093163436004677625233173575987848606408161 : Int) * 1565087686611913347569921368137354025000000 * 62603507464476533902796854725494161 := rfl
  have hBridge21 : ((q11EdgeS000G037082P06U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = N3.frac (3093163436004677625233173575987848606408161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G037082P06LogArgument = N3.frac (3093163436004677625233173575987848606408161) (1565087686611913347569921368137354025000000) := rfl
  have hInt23 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3093163436004677625233173575987848606408161 : Int) * 1565087686611913347569921368137354025000000 = (3093163436004677625233173575987848606408161 : Int) * 1565087686611913347569921368137354025000000 := rfl
  have hBridge26 : ((q11EdgeS000G037082P06U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = q11EdgeS000G037082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G037082P06AtanArgument_exact : q11EdgeS000G037082P06U / q11EdgeS000G037082Y = q11EdgeS000G037082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G037082P06U = N3.frac (1756809949656135136881) (1251034646447456845000) := rfl
  have hBridge2 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16470867365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1756809949656135136881 : Int) * 250206929289491369 * (82354336825000000000 : Int) = (1756809949656135136881 : Int) * 1251034646447456845000 * (16470867365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G037082P06U / q11EdgeS000G037082Y) = N3.frac (1756809949656135136881) (82354336825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G037082P06AtanArgument = N3.frac (1756809949656135136881) (82354336825000000000) := rfl
  have hInt10 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1756809949656135136881 : Int) * 82354336825000000000 = (1756809949656135136881 : Int) * 82354336825000000000 := rfl
  have hBridge13 : (q11EdgeS000G037082P06U / q11EdgeS000G037082Y) = q11EdgeS000G037082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G037082P06LogK : Int := 1
def q11EdgeS000G037082P06LogDown : Rat := ((33953460659 : Rat) / 34359738368)
def q11EdgeS000G037082P06LogUp : Rat := ((1086510741089 : Rat) / 1099511627776)
def q11EdgeS000G037082P06LogY : Rat := ((-406277709 : Rat) / 68313199027)
theorem q11EdgeS000G037082P06LogK_exact : logRed q11EdgeS000G037082P06LogArgument = q11EdgeS000G037082P06LogK := by
  have hBridge1 : q11EdgeS000G037082P06LogArgument = N3.frac (3093163436004677625233173575987848606408161) (1565087686611913347569921368137354025000000) := rfl
  have hInt2 : (1565087686611913347569921368137354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-278800897593002944177340805163826424558559 : Int) * 3093163436004677625233173575987848606408161 + (551008579095543237383322235465273610188520 : Int) * 1565087686611913347569921368137354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G037082P06LogArgument.num = (3093163436004677625233173575987848606408161 : Int) ∧ q11EdgeS000G037082P06LogArgument.den = (1565087686611913347569921368137354025000000 : Nat) := N3.canonical hInt2 (-278800897593002944177340805163826424558559) (551008579095543237383322235465273610188520) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3093163436004677625233173575987848606408161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3093163436004677625233173575987848606408161 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3093163436004677625233173575987848606408161 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565087686611913347569921368137354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565087686611913347569921368137354025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565087686611913347569921368137354025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3130175373223826695139842736274708050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3093163436004677625233173575987848606408161 : Int) * 1 * (3130175373223826695139842736274708050000000 : Int) = (3093163436004677625233173575987848606408161 : Int) * 1565087686611913347569921368137354025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G037082P06LogArgument / pow2z (1 : Int)) = N3.frac (3093163436004677625233173575987848606408161) (3130175373223826695139842736274708050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3130175373223826695139842736274708050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3130175373223826695139842736274708049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3093163436004677625233173575987848606408161 : Int) * 3 ≤ (4 : Int) * 3130175373223826695139842736274708050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3241211184881273904859850217135286380775517 rfl
  have hBridge42 : (q11EdgeS000G037082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3130175373223826695139842736274708050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3130175373223826695139842736274708049999999 rfl
  have hInt45 : (2 : Int) * 3130175373223826695139842736274708050000000 ≤ (3093163436004677625233173575987848606408161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3019139561566379485419835255414129719224483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G037082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G037082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G037082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3093163436004677625233173575987848606408161 : Int) - (Nat.log2 1565087686611913347569921368137354025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G037082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G037082P06LogDown_exact : rdn (q11EdgeS000G037082P06LogArgument / pow2z q11EdgeS000G037082P06LogK) = q11EdgeS000G037082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G037082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G037082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P06LogArgument = N3.frac (3093163436004677625233173575987848606408161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3130175373223826695139842736274708050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3093163436004677625233173575987848606408161 : Int) * 1 * (3130175373223826695139842736274708050000000 : Int) = (3093163436004677625233173575987848606408161 : Int) * 1565087686611913347569921368137354025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P06LogArgument / pow2z q11EdgeS000G037082P06LogK) = N3.frac (3093163436004677625233173575987848606408161) (3130175373223826695139842736274708050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3130175373223826695139842736274708050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086510741088 : Int) * 3130175373223826695139842736274708050000000 ≤ (3093163436004677625233173575987848606408161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1881367434584390903143464671750887360679936 rfl
  have hInt18 : (3093163436004677625233173575987848606408161 : Int) * 1099511627776 < ((1086510741088 : Int)+1) * 3130175373223826695139842736274708050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1248807938639435791996378064523820689320063 rfl
  have hBridge19 : (rdn (q11EdgeS000G037082P06LogArgument / pow2z q11EdgeS000G037082P06LogK)) = N3.frac (1086510741088) 1099511627776 := root129_rdn_cert (1086510741088 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082P06LogDown = N3.frac (33953460659) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086510741088 : Int) * 34359738368 = (33953460659 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G037082P06LogArgument / pow2z q11EdgeS000G037082P06LogK)) = q11EdgeS000G037082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082P06LogUp_exact : rup (q11EdgeS000G037082P06LogArgument / pow2z q11EdgeS000G037082P06LogK) = q11EdgeS000G037082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G037082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G037082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P06LogArgument = N3.frac (3093163436004677625233173575987848606408161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3130175373223826695139842736274708050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3093163436004677625233173575987848606408161 : Int) * 1 * (3130175373223826695139842736274708050000000 : Int) = (3093163436004677625233173575987848606408161 : Int) * 1565087686611913347569921368137354025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P06LogArgument / pow2z q11EdgeS000G037082P06LogK) = N3.frac (3093163436004677625233173575987848606408161) (3130175373223826695139842736274708050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3130175373223826695139842736274708050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086510741089 : Int)-1) * 3130175373223826695139842736274708050000000 < (3093163436004677625233173575987848606408161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1881367434584390903143464671750887360679935 rfl
  have hInt18 : (3093163436004677625233173575987848606408161 : Int) * 1099511627776 ≤ (1086510741089 : Int) * 3130175373223826695139842736274708050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1248807938639435791996378064523820689320064 rfl
  have hBridge19 : (rup (q11EdgeS000G037082P06LogArgument / pow2z q11EdgeS000G037082P06LogK)) = N3.frac (1086510741089) 1099511627776 := root129_rup_cert (1086510741089 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082P06LogUp = N3.frac (1086510741089) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086510741089 : Int) * 1099511627776 = (1086510741089 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G037082P06LogArgument / pow2z q11EdgeS000G037082P06LogK)) = q11EdgeS000G037082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082P06LogY_exact : logCoordinate q11EdgeS000G037082P06LogDown = q11EdgeS000G037082P06LogY := by
  have hBridge1 : q11EdgeS000G037082P06LogDown = N3.frac (33953460659) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((33953460659 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-406277709 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS000G037082P06LogDown - (1 : Rat)) = N3.frac (-406277709) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((33953460659 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (68313199027 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS000G037082P06LogDown + (1 : Rat)) = N3.frac (68313199027) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-406277709 : Int) * 34359738368 * (68313199027 : Int) = (-406277709 : Int) * 34359738368 * (68313199027 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G037082P06LogDown - (1 : Rat)) / (q11EdgeS000G037082P06LogDown + (1 : Rat))) = N3.frac (-406277709) (68313199027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G037082P06LogDown = ((q11EdgeS000G037082P06LogDown - (1 : Rat)) / (q11EdgeS000G037082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G037082P06LogDown = N3.frac (-406277709) (68313199027) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G037082P06LogY = N3.frac (-406277709) (68313199027) := rfl
  have hInt23 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-406277709 : Int) * 68313199027 = (-406277709 : Int) * 68313199027 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G037082P06LogDown = q11EdgeS000G037082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G037082P06LogH0 : Rat := ((852142219587148129156126106967416550446260412209000406073702494677270698075170616183096122330569866956203586668 : Rat) / 852132172696678190812800488169339097563841358606645903042029647757838320329851687679441158780262285546321489865)
def q11EdgeS000G037082P06LogH1 : Rat := ((182602589825036969984113247822210711039323611514511132996821121600020647510137416662813889 : Rat) / 547796143806575567682105894782961778800308241187887677448319136299737985024169472282915555)
def q11EdgeS000G037082P06LogH2 : Rat := ((7825812482692397383316602136982827628142627348645693877695986866528 : Rat) / 39128073839598016732458903838356190269126052053257223559098200718265)
def q11EdgeS000G037082P06LogH3 : Rat := ((239564866143646709394825355626648146960513575 : Rat) / 1676907929754569018201228026392747351981356957)
def q11EdgeS000G037082P06LogH4 : Rat := ((51335110328519123812148 : Rat) / 462002622968948860926171)
def q11EdgeS000G037082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082P06LogP1 : Rat := ((165061576830288681 : Rat) / 4666693161302513746729)
def q11EdgeS000G037082P06LogP2 : Rat := ((27245324145701293131021805796719761 : Rat) / 21778025061747649587028935407698017558199441)
def q11EdgeS000G037082P06LogP3 : Rat := ((4497156164741793317796212248922954698199940487325241 : Rat) / 101631360622332510993399750229496598101626109229239541711943378489)
def q11EdgeS000G037082P06LogP4 : Rat := ((742307687804333898376193920045358100015770266935293965539587567897121 : Rat) / 474282375590108716607883891586979895065201940422413573548328256536569684003609932712481)
def q11EdgeS000G037082P06LogP5 : Rat := ((122526477442229003899418587890662891147648502149040286107977153342229413155994538787401 : Rat) / 2213330318692670625487793475764517136529458074302976371537739344825554078778835552414132879948733209211224649)
def q11EdgeS000G037082P06LogP6 : Rat := ((20224413570075115679632750948519448504168374565387627613425939671117028515737993468336290856970515708081 : Rat) / 10328933461946599316246089518318123735117811007070982468937077911168273041898623167269484522510537096604566714478641272331507923121)
theorem q11EdgeS000G037082P06LogH6_exact : hsum (q11EdgeS000G037082P06LogY ^ 2) 6 0 = q11EdgeS000G037082P06LogH6 := by
  have hBridge1 : q11EdgeS000G037082P06LogY = N3.frac (-406277709) (68313199027) := rfl
  have hInt2 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-406277709 : Int) * (-406277709 : Int) * (4666693161302513746729 : Int) = (165061576830288681 : Int) * 68313199027 * 68313199027 := rfl
  have hBridge6 : (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) = N3.frac (165061576830288681) (4666693161302513746729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P06LogY ^ 2) = (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) := pow_two q11EdgeS000G037082P06LogY
  have hBridge8 : (q11EdgeS000G037082P06LogY ^ 2) = N3.frac (165061576830288681) (4666693161302513746729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G037082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G037082P06LogH5_exact : hsum (q11EdgeS000G037082P06LogY ^ 2) 5 1 = q11EdgeS000G037082P06LogH5 := by
  have hBridge1 : q11EdgeS000G037082P06LogY = N3.frac (-406277709) (68313199027) := rfl
  have hInt2 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-406277709 : Int) * (-406277709 : Int) * (4666693161302513746729 : Int) = (165061576830288681 : Int) * 68313199027 * 68313199027 := rfl
  have hBridge6 : (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) = N3.frac (165061576830288681) (4666693161302513746729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P06LogY ^ 2) = (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) := pow_two q11EdgeS000G037082P06LogY
  have hBridge8 : (q11EdgeS000G037082P06LogY ^ 2) = N3.frac (165061576830288681) (4666693161302513746729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (165061576830288681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4666693161302513746729 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G037082P06LogY ^ 2) * q11EdgeS000G037082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082P06LogY ^ 2) * q11EdgeS000G037082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082P06LogY ^ 2) * q11EdgeS000G037082P06LogH6)) = q11EdgeS000G037082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P06LogY ^ 2) 5 0 q11EdgeS000G037082P06LogH6 q11EdgeS000G037082P06LogH5 q11EdgeS000G037082P06LogH6_exact hBridge32
theorem q11EdgeS000G037082P06LogH4_exact : hsum (q11EdgeS000G037082P06LogY ^ 2) 4 2 = q11EdgeS000G037082P06LogH4 := by
  have hBridge1 : q11EdgeS000G037082P06LogY = N3.frac (-406277709) (68313199027) := rfl
  have hInt2 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-406277709 : Int) * (-406277709 : Int) * (4666693161302513746729 : Int) = (165061576830288681 : Int) * 68313199027 * 68313199027 := rfl
  have hBridge6 : (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) = N3.frac (165061576830288681) (4666693161302513746729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P06LogY ^ 2) = (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) := pow_two q11EdgeS000G037082P06LogY
  have hBridge8 : (q11EdgeS000G037082P06LogY ^ 2) = N3.frac (165061576830288681) (4666693161302513746729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P06LogH4 = N3.frac (51335110328519123812148) (462002622968948860926171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51333624774327651214019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (165061576830288681 : Int) * (1 : Int) * (51333624774327651214019 : Int) = (165061576830288681 : Int) * 4666693161302513746729 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G037082P06LogY ^ 2) * q11EdgeS000G037082P06LogH5) = N3.frac (165061576830288681) (51333624774327651214019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51333624774327651214019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (462002622968948860926171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51333624774327651214019 + (165061576830288681 : Int) * 9) * (462002622968948860926171 : Int) = (51335110328519123812148 : Int) * 9 * 51333624774327651214019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082P06LogY ^ 2) * q11EdgeS000G037082P06LogH5)) = N3.frac (51335110328519123812148) (462002622968948860926171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (462002622968948860926171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (462002622968948860926171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51335110328519123812148 : Int) * 462002622968948860926171 = (51335110328519123812148 : Int) * 462002622968948860926171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082P06LogY ^ 2) * q11EdgeS000G037082P06LogH5)) = q11EdgeS000G037082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P06LogY ^ 2) 4 1 q11EdgeS000G037082P06LogH5 q11EdgeS000G037082P06LogH4 q11EdgeS000G037082P06LogH5_exact hBridge32
theorem q11EdgeS000G037082P06LogH3_exact : hsum (q11EdgeS000G037082P06LogY ^ 2) 3 3 = q11EdgeS000G037082P06LogH3 := by
  have hBridge1 : q11EdgeS000G037082P06LogY = N3.frac (-406277709) (68313199027) := rfl
  have hInt2 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-406277709 : Int) * (-406277709 : Int) * (4666693161302513746729 : Int) = (165061576830288681 : Int) * 68313199027 * 68313199027 := rfl
  have hBridge6 : (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) = N3.frac (165061576830288681) (4666693161302513746729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P06LogY ^ 2) = (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) := pow_two q11EdgeS000G037082P06LogY
  have hBridge8 : (q11EdgeS000G037082P06LogY ^ 2) = N3.frac (165061576830288681) (4666693161302513746729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P06LogH3 = N3.frac (239564866143646709394825355626648146960513575) (1676907929754569018201228026392747351981356957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P06LogH4 = N3.frac (51335110328519123812148) (462002622968948860926171) := rfl
  have hInt19 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (462002622968948860926171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (239558275679224145457318289484678193140193851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (165061576830288681 : Int) * (51335110328519123812148 : Int) * (239558275679224145457318289484678193140193851 : Int) = (941494917509133929580877424279117188532 : Int) * 4666693161302513746729 * 462002622968948860926171 := rfl
  have hBridge23 : ((q11EdgeS000G037082P06LogY ^ 2) * q11EdgeS000G037082P06LogH4) = N3.frac (941494917509133929580877424279117188532) (239558275679224145457318289484678193140193851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (239558275679224145457318289484678193140193851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1676907929754569018201228026392747351981356957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 239558275679224145457318289484678193140193851 + (941494917509133929580877424279117188532 : Int) * 7) * (1676907929754569018201228026392747351981356957 : Int) = (239564866143646709394825355626648146960513575 : Int) * 7 * 239558275679224145457318289484678193140193851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082P06LogY ^ 2) * q11EdgeS000G037082P06LogH4)) = N3.frac (239564866143646709394825355626648146960513575) (1676907929754569018201228026392747351981356957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1676907929754569018201228026392747351981356957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1676907929754569018201228026392747351981356957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (239564866143646709394825355626648146960513575 : Int) * 1676907929754569018201228026392747351981356957 = (239564866143646709394825355626648146960513575 : Int) * 1676907929754569018201228026392747351981356957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082P06LogY ^ 2) * q11EdgeS000G037082P06LogH4)) = q11EdgeS000G037082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P06LogY ^ 2) 3 2 q11EdgeS000G037082P06LogH4 q11EdgeS000G037082P06LogH3 q11EdgeS000G037082P06LogH4_exact hBridge32
theorem q11EdgeS000G037082P06LogH2_exact : hsum (q11EdgeS000G037082P06LogY ^ 2) 2 4 = q11EdgeS000G037082P06LogH2 := by
  have hBridge1 : q11EdgeS000G037082P06LogY = N3.frac (-406277709) (68313199027) := rfl
  have hInt2 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-406277709 : Int) * (-406277709 : Int) * (4666693161302513746729 : Int) = (165061576830288681 : Int) * 68313199027 * 68313199027 := rfl
  have hBridge6 : (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) = N3.frac (165061576830288681) (4666693161302513746729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P06LogY ^ 2) = (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) := pow_two q11EdgeS000G037082P06LogY
  have hBridge8 : (q11EdgeS000G037082P06LogY ^ 2) = N3.frac (165061576830288681) (4666693161302513746729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P06LogH2 = N3.frac (7825812482692397383316602136982827628142627348645693877695986866528) (39128073839598016732458903838356190269126052053257223559098200718265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P06LogH3 = N3.frac (239564866143646709394825355626648146960513575) (1676907929754569018201228026392747351981356957) := rfl
  have hInt19 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1676907929754569018201228026392747351981356957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7825614767919603346491780767671238053825210410651444711819640143653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (165061576830288681 : Int) * (239564866143646709394825355626648146960513575 : Int) * (7825614767919603346491780767671238053825210410651444711819640143653 : Int) = (39542954558807364964273862317914863483387598849833175269344575 : Int) * 4666693161302513746729 * 1676907929754569018201228026392747351981356957 := rfl
  have hBridge23 : ((q11EdgeS000G037082P06LogY ^ 2) * q11EdgeS000G037082P06LogH3) = N3.frac (39542954558807364964273862317914863483387598849833175269344575) (7825614767919603346491780767671238053825210410651444711819640143653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7825614767919603346491780767671238053825210410651444711819640143653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39128073839598016732458903838356190269126052053257223559098200718265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7825614767919603346491780767671238053825210410651444711819640143653 + (39542954558807364964273862317914863483387598849833175269344575 : Int) * 5) * (39128073839598016732458903838356190269126052053257223559098200718265 : Int) = (7825812482692397383316602136982827628142627348645693877695986866528 : Int) * 5 * 7825614767919603346491780767671238053825210410651444711819640143653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082P06LogY ^ 2) * q11EdgeS000G037082P06LogH3)) = N3.frac (7825812482692397383316602136982827628142627348645693877695986866528) (39128073839598016732458903838356190269126052053257223559098200718265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39128073839598016732458903838356190269126052053257223559098200718265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39128073839598016732458903838356190269126052053257223559098200718265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7825812482692397383316602136982827628142627348645693877695986866528 : Int) * 39128073839598016732458903838356190269126052053257223559098200718265 = (7825812482692397383316602136982827628142627348645693877695986866528 : Int) * 39128073839598016732458903838356190269126052053257223559098200718265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082P06LogY ^ 2) * q11EdgeS000G037082P06LogH3)) = q11EdgeS000G037082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P06LogY ^ 2) 2 3 q11EdgeS000G037082P06LogH3 q11EdgeS000G037082P06LogH2 q11EdgeS000G037082P06LogH3_exact hBridge32
theorem q11EdgeS000G037082P06LogH1_exact : hsum (q11EdgeS000G037082P06LogY ^ 2) 1 5 = q11EdgeS000G037082P06LogH1 := by
  have hBridge1 : q11EdgeS000G037082P06LogY = N3.frac (-406277709) (68313199027) := rfl
  have hInt2 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-406277709 : Int) * (-406277709 : Int) * (4666693161302513746729 : Int) = (165061576830288681 : Int) * 68313199027 * 68313199027 := rfl
  have hBridge6 : (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) = N3.frac (165061576830288681) (4666693161302513746729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P06LogY ^ 2) = (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) := pow_two q11EdgeS000G037082P06LogY
  have hBridge8 : (q11EdgeS000G037082P06LogY ^ 2) = N3.frac (165061576830288681) (4666693161302513746729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P06LogH1 = N3.frac (182602589825036969984113247822210711039323611514511132996821121600020647510137416662813889) (547796143806575567682105894782961778800308241187887677448319136299737985024169472282915555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P06LogH2 = N3.frac (7825812482692397383316602136982827628142627348645693877695986866528) (39128073839598016732458903838356190269126052053257223559098200718265) := rfl
  have hInt19 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39128073839598016732458903838356190269126052053257223559098200718265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (182598714602191855894035298260987259600102747062629225816106378766579328341389824094305185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (165061576830288681 : Int) * (7825812482692397383316602136982827628142627348645693877695986866528 : Int) * (182598714602191855894035298260987259600102747062629225816106378766579328341389824094305185 : Int) = (1291740948371363359316520407817146406954817293969060238247611147106389582530856169568 : Int) * 4666693161302513746729 * 39128073839598016732458903838356190269126052053257223559098200718265 := rfl
  have hBridge23 : ((q11EdgeS000G037082P06LogY ^ 2) * q11EdgeS000G037082P06LogH2) = N3.frac (1291740948371363359316520407817146406954817293969060238247611147106389582530856169568) (182598714602191855894035298260987259600102747062629225816106378766579328341389824094305185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182598714602191855894035298260987259600102747062629225816106378766579328341389824094305185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (547796143806575567682105894782961778800308241187887677448319136299737985024169472282915555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 182598714602191855894035298260987259600102747062629225816106378766579328341389824094305185 + (1291740948371363359316520407817146406954817293969060238247611147106389582530856169568 : Int) * 3) * (547796143806575567682105894782961778800308241187887677448319136299737985024169472282915555 : Int) = (182602589825036969984113247822210711039323611514511132996821121600020647510137416662813889 : Int) * 3 * 182598714602191855894035298260987259600102747062629225816106378766579328341389824094305185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082P06LogY ^ 2) * q11EdgeS000G037082P06LogH2)) = N3.frac (182602589825036969984113247822210711039323611514511132996821121600020647510137416662813889) (547796143806575567682105894782961778800308241187887677448319136299737985024169472282915555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (547796143806575567682105894782961778800308241187887677448319136299737985024169472282915555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (547796143806575567682105894782961778800308241187887677448319136299737985024169472282915555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182602589825036969984113247822210711039323611514511132996821121600020647510137416662813889 : Int) * 547796143806575567682105894782961778800308241187887677448319136299737985024169472282915555 = (182602589825036969984113247822210711039323611514511132996821121600020647510137416662813889 : Int) * 547796143806575567682105894782961778800308241187887677448319136299737985024169472282915555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082P06LogY ^ 2) * q11EdgeS000G037082P06LogH2)) = q11EdgeS000G037082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P06LogY ^ 2) 1 4 q11EdgeS000G037082P06LogH2 q11EdgeS000G037082P06LogH1 q11EdgeS000G037082P06LogH2_exact hBridge32
theorem q11EdgeS000G037082P06LogH0_exact : hsum (q11EdgeS000G037082P06LogY ^ 2) 0 6 = q11EdgeS000G037082P06LogH0 := by
  have hBridge1 : q11EdgeS000G037082P06LogY = N3.frac (-406277709) (68313199027) := rfl
  have hInt2 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-406277709 : Int) * (-406277709 : Int) * (4666693161302513746729 : Int) = (165061576830288681 : Int) * 68313199027 * 68313199027 := rfl
  have hBridge6 : (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) = N3.frac (165061576830288681) (4666693161302513746729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P06LogY ^ 2) = (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) := pow_two q11EdgeS000G037082P06LogY
  have hBridge8 : (q11EdgeS000G037082P06LogY ^ 2) = N3.frac (165061576830288681) (4666693161302513746729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P06LogH0 = N3.frac (852142219587148129156126106967416550446260412209000406073702494677270698075170616183096122330569866956203586668) (852132172696678190812800488169339097563841358606645903042029647757838320329851687679441158780262285546321489865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P06LogH1 = N3.frac (182602589825036969984113247822210711039323611514511132996821121600020647510137416662813889) (547796143806575567682105894782961778800308241187887677448319136299737985024169472282915555) := rfl
  have hInt19 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (547796143806575567682105894782961778800308241187887677448319136299737985024169472282915555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (852132172696678190812800488169339097563841358606645903042029647757838320329851687679441158780262285546321489865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (165061576830288681 : Int) * (182602589825036969984113247822210711039323611514511132996821121600020647510137416662813889 : Int) * (852132172696678190812800488169339097563841358606645903042029647757838320329851687679441158780262285546321489865 : Int) = (10046890469938343325618798077452882419053602354503031672846919432377745318928503654963550307581409882096803 : Int) * 4666693161302513746729 * 547796143806575567682105894782961778800308241187887677448319136299737985024169472282915555 := rfl
  have hBridge23 : ((q11EdgeS000G037082P06LogY ^ 2) * q11EdgeS000G037082P06LogH1) = N3.frac (10046890469938343325618798077452882419053602354503031672846919432377745318928503654963550307581409882096803) (852132172696678190812800488169339097563841358606645903042029647757838320329851687679441158780262285546321489865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (852132172696678190812800488169339097563841358606645903042029647757838320329851687679441158780262285546321489865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (852132172696678190812800488169339097563841358606645903042029647757838320329851687679441158780262285546321489865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 852132172696678190812800488169339097563841358606645903042029647757838320329851687679441158780262285546321489865 + (10046890469938343325618798077452882419053602354503031672846919432377745318928503654963550307581409882096803 : Int) * 1) * (852132172696678190812800488169339097563841358606645903042029647757838320329851687679441158780262285546321489865 : Int) = (852142219587148129156126106967416550446260412209000406073702494677270698075170616183096122330569866956203586668 : Int) * 1 * 852132172696678190812800488169339097563841358606645903042029647757838320329851687679441158780262285546321489865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082P06LogY ^ 2) * q11EdgeS000G037082P06LogH1)) = N3.frac (852142219587148129156126106967416550446260412209000406073702494677270698075170616183096122330569866956203586668) (852132172696678190812800488169339097563841358606645903042029647757838320329851687679441158780262285546321489865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (852132172696678190812800488169339097563841358606645903042029647757838320329851687679441158780262285546321489865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (852132172696678190812800488169339097563841358606645903042029647757838320329851687679441158780262285546321489865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (852142219587148129156126106967416550446260412209000406073702494677270698075170616183096122330569866956203586668 : Int) * 852132172696678190812800488169339097563841358606645903042029647757838320329851687679441158780262285546321489865 = (852142219587148129156126106967416550446260412209000406073702494677270698075170616183096122330569866956203586668 : Int) * 852132172696678190812800488169339097563841358606645903042029647757838320329851687679441158780262285546321489865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082P06LogY ^ 2) * q11EdgeS000G037082P06LogH1)) = q11EdgeS000G037082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P06LogY ^ 2) 0 5 q11EdgeS000G037082P06LogH1 q11EdgeS000G037082P06LogH0 q11EdgeS000G037082P06LogH1_exact hBridge32
theorem q11EdgeS000G037082P06LogP0_exact : (q11EdgeS000G037082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G037082P06LogP0 := by
  have hBridge1 : q11EdgeS000G037082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G037082P06LogP1_exact : (q11EdgeS000G037082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G037082P06LogP1 := by
  have hBridge1 : q11EdgeS000G037082P06LogP1 = N3.frac (165061576830288681) (4666693161302513746729) := rfl
  have hBridge2 : q11EdgeS000G037082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082P06LogY = N3.frac (-406277709) (68313199027) := rfl
  have hInt4 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-406277709 : Int) * (-406277709 : Int) * (4666693161302513746729 : Int) = (165061576830288681 : Int) * 68313199027 * 68313199027 := rfl
  have hBridge8 : (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) = N3.frac (165061576830288681) (4666693161302513746729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P06LogY ^ 2) = (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) := pow_two q11EdgeS000G037082P06LogY
  have hBridge10 : (q11EdgeS000G037082P06LogY ^ 2) = N3.frac (165061576830288681) (4666693161302513746729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (165061576830288681 : Int) * (4666693161302513746729 : Int) = (165061576830288681 : Int) * 1 * 4666693161302513746729 := rfl
  have hBridge15 : (q11EdgeS000G037082P06LogP0 * (q11EdgeS000G037082P06LogY ^ 2)) = N3.frac (165061576830288681) (4666693161302513746729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (165061576830288681 : Int) * 4666693161302513746729 = (165061576830288681 : Int) * 4666693161302513746729 := rfl
  have hBridge19 : (q11EdgeS000G037082P06LogP0 * (q11EdgeS000G037082P06LogY ^ 2)) = q11EdgeS000G037082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P06LogY ^ 2) 0 q11EdgeS000G037082P06LogP0 q11EdgeS000G037082P06LogP1 q11EdgeS000G037082P06LogP0_exact hBridge19
theorem q11EdgeS000G037082P06LogP2_exact : (q11EdgeS000G037082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G037082P06LogP2 := by
  have hBridge1 : q11EdgeS000G037082P06LogP2 = N3.frac (27245324145701293131021805796719761) (21778025061747649587028935407698017558199441) := rfl
  have hBridge2 : q11EdgeS000G037082P06LogP1 = N3.frac (165061576830288681) (4666693161302513746729) := rfl
  have hBridge3 : q11EdgeS000G037082P06LogY = N3.frac (-406277709) (68313199027) := rfl
  have hInt4 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-406277709 : Int) * (-406277709 : Int) * (4666693161302513746729 : Int) = (165061576830288681 : Int) * 68313199027 * 68313199027 := rfl
  have hBridge8 : (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) = N3.frac (165061576830288681) (4666693161302513746729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P06LogY ^ 2) = (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) := pow_two q11EdgeS000G037082P06LogY
  have hBridge10 : (q11EdgeS000G037082P06LogY ^ 2) = N3.frac (165061576830288681) (4666693161302513746729) := hBridge9.trans hBridge8
  have hInt11 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21778025061747649587028935407698017558199441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (165061576830288681 : Int) * (165061576830288681 : Int) * (21778025061747649587028935407698017558199441 : Int) = (27245324145701293131021805796719761 : Int) * 4666693161302513746729 * 4666693161302513746729 := rfl
  have hBridge15 : (q11EdgeS000G037082P06LogP1 * (q11EdgeS000G037082P06LogY ^ 2)) = N3.frac (27245324145701293131021805796719761) (21778025061747649587028935407698017558199441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21778025061747649587028935407698017558199441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21778025061747649587028935407698017558199441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27245324145701293131021805796719761 : Int) * 21778025061747649587028935407698017558199441 = (27245324145701293131021805796719761 : Int) * 21778025061747649587028935407698017558199441 := rfl
  have hBridge19 : (q11EdgeS000G037082P06LogP1 * (q11EdgeS000G037082P06LogY ^ 2)) = q11EdgeS000G037082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P06LogY ^ 2) 1 q11EdgeS000G037082P06LogP1 q11EdgeS000G037082P06LogP2 q11EdgeS000G037082P06LogP1_exact hBridge19
theorem q11EdgeS000G037082P06LogP3_exact : (q11EdgeS000G037082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G037082P06LogP3 := by
  have hBridge1 : q11EdgeS000G037082P06LogP3 = N3.frac (4497156164741793317796212248922954698199940487325241) (101631360622332510993399750229496598101626109229239541711943378489) := rfl
  have hBridge2 : q11EdgeS000G037082P06LogP2 = N3.frac (27245324145701293131021805796719761) (21778025061747649587028935407698017558199441) := rfl
  have hBridge3 : q11EdgeS000G037082P06LogY = N3.frac (-406277709) (68313199027) := rfl
  have hInt4 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-406277709 : Int) * (-406277709 : Int) * (4666693161302513746729 : Int) = (165061576830288681 : Int) * 68313199027 * 68313199027 := rfl
  have hBridge8 : (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) = N3.frac (165061576830288681) (4666693161302513746729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P06LogY ^ 2) = (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) := pow_two q11EdgeS000G037082P06LogY
  have hBridge10 : (q11EdgeS000G037082P06LogY ^ 2) = N3.frac (165061576830288681) (4666693161302513746729) := hBridge9.trans hBridge8
  have hInt11 : (21778025061747649587028935407698017558199441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (101631360622332510993399750229496598101626109229239541711943378489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27245324145701293131021805796719761 : Int) * (165061576830288681 : Int) * (101631360622332510993399750229496598101626109229239541711943378489 : Int) = (4497156164741793317796212248922954698199940487325241 : Int) * 21778025061747649587028935407698017558199441 * 4666693161302513746729 := rfl
  have hBridge15 : (q11EdgeS000G037082P06LogP2 * (q11EdgeS000G037082P06LogY ^ 2)) = N3.frac (4497156164741793317796212248922954698199940487325241) (101631360622332510993399750229496598101626109229239541711943378489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101631360622332510993399750229496598101626109229239541711943378489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (101631360622332510993399750229496598101626109229239541711943378489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4497156164741793317796212248922954698199940487325241 : Int) * 101631360622332510993399750229496598101626109229239541711943378489 = (4497156164741793317796212248922954698199940487325241 : Int) * 101631360622332510993399750229496598101626109229239541711943378489 := rfl
  have hBridge19 : (q11EdgeS000G037082P06LogP2 * (q11EdgeS000G037082P06LogY ^ 2)) = q11EdgeS000G037082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P06LogY ^ 2) 2 q11EdgeS000G037082P06LogP2 q11EdgeS000G037082P06LogP3 q11EdgeS000G037082P06LogP2_exact hBridge19
theorem q11EdgeS000G037082P06LogP4_exact : (q11EdgeS000G037082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G037082P06LogP4 := by
  have hBridge1 : q11EdgeS000G037082P06LogP4 = N3.frac (742307687804333898376193920045358100015770266935293965539587567897121) (474282375590108716607883891586979895065201940422413573548328256536569684003609932712481) := rfl
  have hBridge2 : q11EdgeS000G037082P06LogP3 = N3.frac (4497156164741793317796212248922954698199940487325241) (101631360622332510993399750229496598101626109229239541711943378489) := rfl
  have hBridge3 : q11EdgeS000G037082P06LogY = N3.frac (-406277709) (68313199027) := rfl
  have hInt4 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-406277709 : Int) * (-406277709 : Int) * (4666693161302513746729 : Int) = (165061576830288681 : Int) * 68313199027 * 68313199027 := rfl
  have hBridge8 : (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) = N3.frac (165061576830288681) (4666693161302513746729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P06LogY ^ 2) = (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) := pow_two q11EdgeS000G037082P06LogY
  have hBridge10 : (q11EdgeS000G037082P06LogY ^ 2) = N3.frac (165061576830288681) (4666693161302513746729) := hBridge9.trans hBridge8
  have hInt11 : (101631360622332510993399750229496598101626109229239541711943378489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (474282375590108716607883891586979895065201940422413573548328256536569684003609932712481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4497156164741793317796212248922954698199940487325241 : Int) * (165061576830288681 : Int) * (474282375590108716607883891586979895065201940422413573548328256536569684003609932712481 : Int) = (742307687804333898376193920045358100015770266935293965539587567897121 : Int) * 101631360622332510993399750229496598101626109229239541711943378489 * 4666693161302513746729 := rfl
  have hBridge15 : (q11EdgeS000G037082P06LogP3 * (q11EdgeS000G037082P06LogY ^ 2)) = N3.frac (742307687804333898376193920045358100015770266935293965539587567897121) (474282375590108716607883891586979895065201940422413573548328256536569684003609932712481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (474282375590108716607883891586979895065201940422413573548328256536569684003609932712481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (474282375590108716607883891586979895065201940422413573548328256536569684003609932712481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (742307687804333898376193920045358100015770266935293965539587567897121 : Int) * 474282375590108716607883891586979895065201940422413573548328256536569684003609932712481 = (742307687804333898376193920045358100015770266935293965539587567897121 : Int) * 474282375590108716607883891586979895065201940422413573548328256536569684003609932712481 := rfl
  have hBridge19 : (q11EdgeS000G037082P06LogP3 * (q11EdgeS000G037082P06LogY ^ 2)) = q11EdgeS000G037082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P06LogY ^ 2) 3 q11EdgeS000G037082P06LogP3 q11EdgeS000G037082P06LogP4 q11EdgeS000G037082P06LogP3_exact hBridge19
theorem q11EdgeS000G037082P06LogP5_exact : (q11EdgeS000G037082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G037082P06LogP5 := by
  have hBridge1 : q11EdgeS000G037082P06LogP5 = N3.frac (122526477442229003899418587890662891147648502149040286107977153342229413155994538787401) (2213330318692670625487793475764517136529458074302976371537739344825554078778835552414132879948733209211224649) := rfl
  have hBridge2 : q11EdgeS000G037082P06LogP4 = N3.frac (742307687804333898376193920045358100015770266935293965539587567897121) (474282375590108716607883891586979895065201940422413573548328256536569684003609932712481) := rfl
  have hBridge3 : q11EdgeS000G037082P06LogY = N3.frac (-406277709) (68313199027) := rfl
  have hInt4 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-406277709 : Int) * (-406277709 : Int) * (4666693161302513746729 : Int) = (165061576830288681 : Int) * 68313199027 * 68313199027 := rfl
  have hBridge8 : (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) = N3.frac (165061576830288681) (4666693161302513746729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P06LogY ^ 2) = (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) := pow_two q11EdgeS000G037082P06LogY
  have hBridge10 : (q11EdgeS000G037082P06LogY ^ 2) = N3.frac (165061576830288681) (4666693161302513746729) := hBridge9.trans hBridge8
  have hInt11 : (474282375590108716607883891586979895065201940422413573548328256536569684003609932712481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2213330318692670625487793475764517136529458074302976371537739344825554078778835552414132879948733209211224649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (742307687804333898376193920045358100015770266935293965539587567897121 : Int) * (165061576830288681 : Int) * (2213330318692670625487793475764517136529458074302976371537739344825554078778835552414132879948733209211224649 : Int) = (122526477442229003899418587890662891147648502149040286107977153342229413155994538787401 : Int) * 474282375590108716607883891586979895065201940422413573548328256536569684003609932712481 * 4666693161302513746729 := rfl
  have hBridge15 : (q11EdgeS000G037082P06LogP4 * (q11EdgeS000G037082P06LogY ^ 2)) = N3.frac (122526477442229003899418587890662891147648502149040286107977153342229413155994538787401) (2213330318692670625487793475764517136529458074302976371537739344825554078778835552414132879948733209211224649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2213330318692670625487793475764517136529458074302976371537739344825554078778835552414132879948733209211224649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2213330318692670625487793475764517136529458074302976371537739344825554078778835552414132879948733209211224649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122526477442229003899418587890662891147648502149040286107977153342229413155994538787401 : Int) * 2213330318692670625487793475764517136529458074302976371537739344825554078778835552414132879948733209211224649 = (122526477442229003899418587890662891147648502149040286107977153342229413155994538787401 : Int) * 2213330318692670625487793475764517136529458074302976371537739344825554078778835552414132879948733209211224649 := rfl
  have hBridge19 : (q11EdgeS000G037082P06LogP4 * (q11EdgeS000G037082P06LogY ^ 2)) = q11EdgeS000G037082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P06LogY ^ 2) 4 q11EdgeS000G037082P06LogP4 q11EdgeS000G037082P06LogP5 q11EdgeS000G037082P06LogP4_exact hBridge19
theorem q11EdgeS000G037082P06LogP6_exact : (q11EdgeS000G037082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G037082P06LogP6 := by
  have hBridge1 : q11EdgeS000G037082P06LogP6 = N3.frac (20224413570075115679632750948519448504168374565387627613425939671117028515737993468336290856970515708081) (10328933461946599316246089518318123735117811007070982468937077911168273041898623167269484522510537096604566714478641272331507923121) := rfl
  have hBridge2 : q11EdgeS000G037082P06LogP5 = N3.frac (122526477442229003899418587890662891147648502149040286107977153342229413155994538787401) (2213330318692670625487793475764517136529458074302976371537739344825554078778835552414132879948733209211224649) := rfl
  have hBridge3 : q11EdgeS000G037082P06LogY = N3.frac (-406277709) (68313199027) := rfl
  have hInt4 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-406277709 : Int) * (-406277709 : Int) * (4666693161302513746729 : Int) = (165061576830288681 : Int) * 68313199027 * 68313199027 := rfl
  have hBridge8 : (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) = N3.frac (165061576830288681) (4666693161302513746729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P06LogY ^ 2) = (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) := pow_two q11EdgeS000G037082P06LogY
  have hBridge10 : (q11EdgeS000G037082P06LogY ^ 2) = N3.frac (165061576830288681) (4666693161302513746729) := hBridge9.trans hBridge8
  have hInt11 : (2213330318692670625487793475764517136529458074302976371537739344825554078778835552414132879948733209211224649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10328933461946599316246089518318123735117811007070982468937077911168273041898623167269484522510537096604566714478641272331507923121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122526477442229003899418587890662891147648502149040286107977153342229413155994538787401 : Int) * (165061576830288681 : Int) * (10328933461946599316246089518318123735117811007070982468937077911168273041898623167269484522510537096604566714478641272331507923121 : Int) = (20224413570075115679632750948519448504168374565387627613425939671117028515737993468336290856970515708081 : Int) * 2213330318692670625487793475764517136529458074302976371537739344825554078778835552414132879948733209211224649 * 4666693161302513746729 := rfl
  have hBridge15 : (q11EdgeS000G037082P06LogP5 * (q11EdgeS000G037082P06LogY ^ 2)) = N3.frac (20224413570075115679632750948519448504168374565387627613425939671117028515737993468336290856970515708081) (10328933461946599316246089518318123735117811007070982468937077911168273041898623167269484522510537096604566714478641272331507923121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10328933461946599316246089518318123735117811007070982468937077911168273041898623167269484522510537096604566714478641272331507923121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10328933461946599316246089518318123735117811007070982468937077911168273041898623167269484522510537096604566714478641272331507923121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20224413570075115679632750948519448504168374565387627613425939671117028515737993468336290856970515708081 : Int) * 10328933461946599316246089518318123735117811007070982468937077911168273041898623167269484522510537096604566714478641272331507923121 = (20224413570075115679632750948519448504168374565387627613425939671117028515737993468336290856970515708081 : Int) * 10328933461946599316246089518318123735117811007070982468937077911168273041898623167269484522510537096604566714478641272331507923121 := rfl
  have hBridge19 : (q11EdgeS000G037082P06LogP5 * (q11EdgeS000G037082P06LogY ^ 2)) = q11EdgeS000G037082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P06LogY ^ 2) 5 q11EdgeS000G037082P06LogP5 q11EdgeS000G037082P06LogP6 q11EdgeS000G037082P06LogP5_exact hBridge19
def q11EdgeS000G037082P06LogPositive : QI := ⟨((749045023991 : Rat) / 1099511627776), ((749045023993 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082P06LogPositive_exact : logPos q11EdgeS000G037082P06LogArgument q11EdgeS000G037082P06LogK = q11EdgeS000G037082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G037082P06LogArgument q11EdgeS000G037082P06LogK q11EdgeS000G037082P06LogDown q11EdgeS000G037082P06LogUp q11EdgeS000G037082P06LogY q11EdgeS000G037082P06LogH0 q11EdgeS000G037082P06LogP6 q11EdgeS000G037082P06LogPositive
    q11EdgeS000G037082P06LogDown_exact q11EdgeS000G037082P06LogUp_exact q11EdgeS000G037082P06LogY_exact q11EdgeS000G037082P06LogH0_exact q11EdgeS000G037082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P06LogDown = N3.frac (33953460659) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G037082P06LogUp = N3.frac (1086510741089) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G037082P06LogY = N3.frac (-406277709) (68313199027) := rfl
  have hBridge7 : q11EdgeS000G037082P06LogH0 = N3.frac (852142219587148129156126106967416550446260412209000406073702494677270698075170616183096122330569866956203586668) (852132172696678190812800488169339097563841358606645903042029647757838320329851687679441158780262285546321489865) := rfl
  have hBridge8 : q11EdgeS000G037082P06LogP6 = N3.frac (20224413570075115679632750948519448504168374565387627613425939671117028515737993468336290856970515708081) (10328933461946599316246089518318123735117811007070982468937077911168273041898623167269484522510537096604566714478641272331507923121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (33953460659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33953460658 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G037082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (68313199027 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68313199026 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-406277709 : Int) * 1 < (0 : Int) * 68313199027 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406277708 rfl
  have hBridge16 : q11EdgeS000G037082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G037082P06LogY) = N3.frac (406277709) (68313199027) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-406277709) (68313199027))
  have hInt18 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (852132172696678190812800488169339097563841358606645903042029647757838320329851687679441158780262285546321489865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58211874710738112550765122647554820650931265569149880979424316073315913475980538629837507655891566071787765364874908361355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-406277709 : Int) * (852142219587148129156126106967416550446260412209000406073702494677270698075170616183096122330569866956203586668 : Int) * (58211874710738112550765122647554820650931265569149880979424316073315913475980538629837507655891566071787765364874908361355 : Int) = (-346206388716041467757187018053810933763989607889668314159693534685066233586811027726986617107247666211401196529057983612 : Int) * 68313199027 * 852132172696678190812800488169339097563841358606645903042029647757838320329851687679441158780262285546321489865 := rfl
  have hBridge22 : (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogH0) = N3.frac (-346206388716041467757187018053810933763989607889668314159693534685066233586811027726986617107247666211401196529057983612) (58211874710738112550765122647554820650931265569149880979424316073315913475980538629837507655891566071787765364874908361355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (58211874710738112550765122647554820650931265569149880979424316073315913475980538629837507655891566071787765364874908361355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58211874710738112550765122647554820650931265569149880979424316073315913475980538629837507655891566071787765364874908361355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-346206388716041467757187018053810933763989607889668314159693534685066233586811027726986617107247666211401196529057983612 : Int) * (58211874710738112550765122647554820650931265569149880979424316073315913475980538629837507655891566071787765364874908361355 : Int) = (-692412777432082935514374036107621867527979215779336628319387069370132467173622055453973234214495332422802393058115967224 : Int) * 1 * 58211874710738112550765122647554820650931265569149880979424316073315913475980538629837507655891566071787765364874908361355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogH0)) = N3.frac (-692412777432082935514374036107621867527979215779336628319387069370132467173622055453973234214495332422802393058115967224) (58211874710738112550765122647554820650931265569149880979424316073315913475980538629837507655891566071787765364874908361355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10328933461946599316246089518318123735117811007070982468937077911168273041898623167269484522510537096604566714478641272331507923121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (705602487322598169936541227775324549018315652618611329716926448485443662399099354382953408329958382385014491883278903777318809075192288003267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (406277709 : Int) * (20224413570075115679632750948519448504168374565387627613425939671117028515737993468336290856970515708081 : Int) * (705602487322598169936541227775324549018315652618611329716926448485443662399099354382953408329958382385014491883278903777318809075192288003267 : Int) = (8216728411118628956231172016732058480217004168679556043727828410753639816261702430572632290927627802427661466429 : Int) * 68313199027 * 10328933461946599316246089518318123735117811007070982468937077911168273041898623167269484522510537096604566714478641272331507923121 := rfl
  have hBridge32 : ((-q11EdgeS000G037082P06LogY) * q11EdgeS000G037082P06LogP6) = N3.frac (8216728411118628956231172016732058480217004168679556043727828410753639816261702430572632290927627802427661466429) (705602487322598169936541227775324549018315652618611329716926448485443662399099354382953408329958382385014491883278903777318809075192288003267) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (68313199027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-406277709 : Int) * (-406277709 : Int) * (4666693161302513746729 : Int) = (165061576830288681 : Int) * 68313199027 * 68313199027 := rfl
  have hBridge37 : (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) = N3.frac (165061576830288681) (4666693161302513746729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G037082P06LogY ^ 2) = (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogY) := pow_two q11EdgeS000G037082P06LogY
  have hBridge39 : (q11EdgeS000G037082P06LogY ^ 2) = N3.frac (165061576830288681) (4666693161302513746729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4666693161302513746729 - (165061576830288681 : Int) * 1) * (4666693161302513746729 : Int) = (4666528099725683458048 : Int) * 1 * 4666693161302513746729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G037082P06LogY ^ 2)) = N3.frac (4666528099725683458048) (4666693161302513746729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (705602487322598169936541227775324549018315652618611329716926448485443662399099354382953408329958382385014491883278903777318809075192288003267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4666693161302513746729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (705577530065896866981598342904788852887232843318673740890314120251278735490642041253218728157911029504347335966496011615153301788987546927104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4666528099725683458048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8216728411118628956231172016732058480217004168679556043727828410753639816261702430572632290927627802427661466429 : Int) * 4666693161302513746729 * (705577530065896866981598342904788852887232843318673740890314120251278735490642041253218728157911029504347335966496011615153301788987546927104 : Int) = (8216728411118628956231172016732058480217004168679556043727828410753639816261702430572632290927627802427661466429 : Int) * 705602487322598169936541227775324549018315652618611329716926448485443662399099354382953408329958382385014491883278903777318809075192288003267 * (4666528099725683458048 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G037082P06LogY) * q11EdgeS000G037082P06LogP6) / ((1 : Rat) - (q11EdgeS000G037082P06LogY ^ 2))) = N3.frac (8216728411118628956231172016732058480217004168679556043727828410753639816261702430572632290927627802427661466429) (705577530065896866981598342904788852887232843318673740890314120251278735490642041253218728157911029504347335966496011615153301788987546927104) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (705577530065896866981598342904788852887232843318673740890314120251278735490642041253218728157911029504347335966496011615153301788987546927104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (352788765032948433490799171452394426443616421659336870445157060125639367745321020626609364078955514752173667983248005807576650894493773463552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8216728411118628956231172016732058480217004168679556043727828410753639816261702430572632290927627802427661466429 : Int) * (352788765032948433490799171452394426443616421659336870445157060125639367745321020626609364078955514752173667983248005807576650894493773463552 : Int) = (8216728411118628956231172016732058480217004168679556043727828410753639816261702430572632290927627802427661466429 : Int) * 1 * 705577530065896866981598342904788852887232843318673740890314120251278735490642041253218728157911029504347335966496011615153301788987546927104 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G037082P06LogY) * q11EdgeS000G037082P06LogP6) / ((1 : Rat) - (q11EdgeS000G037082P06LogY ^ 2)))) = N3.frac (8216728411118628956231172016732058480217004168679556043727828410753639816261702430572632290927627802427661466429) (352788765032948433490799171452394426443616421659336870445157060125639367745321020626609364078955514752173667983248005807576650894493773463552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G037082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G037082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G037082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G037082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1086510741089 : Int) * 34359738368 - (33953460659 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS000G037082P06LogUp - q11EdgeS000G037082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086510741088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (33953460659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (1086510741088 : Int) = (1 : Int) * 1099511627776 * (33953460659 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G037082P06LogUp - q11EdgeS000G037082P06LogDown) / q11EdgeS000G037082P06LogDown) = N3.frac (1) (1086510741088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (58211874710738112550765122647554820650931265569149880979424316073315913475980538629837507655891566071787765364874908361355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (352788765032948433490799171452394426443616421659336870445157060125639367745321020626609364078955514752173667983248005807576650894493773463552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (135823674537685146893957681009171854180792322338844695121385468148371156581948592941244605170397873179586862173550482235917010594380102783467520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-692412777432082935514374036107621867527979215779336628319387069370132467173622055453973234214495332422802393058115967224 : Int) * 352788765032948433490799171452394426443616421659336870445157060125639367745321020626609364078955514752173667983248005807576650894493773463552 - (8216728411118628956231172016732058480217004168679556043727828410753639816261702430572632290927627802427661466429 : Int) * 58211874710738112550765122647554820650931265569149880979424316073315913475980538629837507655891566071787765364874908361355) * (135823674537685146893957681009171854180792322338844695121385468148371156581948592941244605170397873179586862173550482235917010594380102783467520 : Int) = (-1615581841247960290699882791161370424790100413068774365608122053591180147200747388539461036473697117741436794435401049833507869986107938084541 : Int) * 58211874710738112550765122647554820650931265569149880979424316073315913475980538629837507655891566071787765364874908361355 * 352788765032948433490799171452394426443616421659336870445157060125639367745321020626609364078955514752173667983248005807576650894493773463552 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P06LogY) * q11EdgeS000G037082P06LogP6) / ((1 : Rat) - (q11EdgeS000G037082P06LogY ^ 2))))) = N3.frac (-1615581841247960290699882791161370424790100413068774365608122053591180147200747388539461036473697117741436794435401049833507869986107938084541) (135823674537685146893957681009171854180792322338844695121385468148371156581948592941244605170397873179586862173550482235917010594380102783467520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G037082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (135823674537685146893957681009171854180792322338844695121385468148371156581948592941244605170397873179586862173550482235917010594380102783467520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12953154996651186646838920689503846567229492410549611580027148070180049570269450468182049290694987600287138192515419219581318911970148352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1615581841247960290699882791161370424790100413068774365608122053591180147200747388539461036473697117741436794435401049833507869986107938084541 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 135823674537685146893957681009171854180792322338844695121385468148371156581948592941244605170397873179586862173550482235917010594380102783467520) * (12953154996651186646838920689503846567229492410549611580027148070180049570269450468182049290694987600287138192515419219581318911970148352000000000000000000000 : Int) = (8824368974479687926472726520933903180730993908495311022375332528542072769830936818169546481978797979155279673838832611811573092136258758772845730208452552659 : Int) * 135823674537685146893957681009171854180792322338844695121385468148371156581948592941244605170397873179586862173550482235917010594380102783467520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P06LogY) * q11EdgeS000G037082P06LogP6) / ((1 : Rat) - (q11EdgeS000G037082P06LogY ^ 2))))) + ((q11EdgeS000G037082P06LogK : Rat) * L2.lo)) = N3.frac (8824368974479687926472726520933903180730993908495311022375332528542072769830936818169546481978797979155279673838832611811573092136258758772845730208452552659) (12953154996651186646838920689503846567229492410549611580027148070180049570269450468182049290694987600287138192515419219581318911970148352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (58211874710738112550765122647554820650931265569149880979424316073315913475980538629837507655891566071787765364874908361355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (352788765032948433490799171452394426443616421659336870445157060125639367745321020626609364078955514752173667983248005807576650894493773463552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (135823674537685146893957681009171854180792322338844695121385468148371156581948592941244605170397873179586862173550482235917010594380102783467520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-692412777432082935514374036107621867527979215779336628319387069370132467173622055453973234214495332422802393058115967224 : Int) * 352788765032948433490799171452394426443616421659336870445157060125639367745321020626609364078955514752173667983248005807576650894493773463552 + (8216728411118628956231172016732058480217004168679556043727828410753639816261702430572632290927627802427661466429 : Int) * 58211874710738112550765122647554820650931265569149880979424316073315913475980538629837507655891566071787765364874908361355) * (135823674537685146893957681009171854180792322338844695121385468148371156581948592941244605170397873179586862173550482235917010594380102783467520 : Int) = (-1615581841247960290699882784834489548228756116770771912724437023824086937317489234869033160193394459219925922894474185819234462116808608934211 : Int) * 58211874710738112550765122647554820650931265569149880979424316073315913475980538629837507655891566071787765364874908361355 * 352788765032948433490799171452394426443616421659336870445157060125639367745321020626609364078955514752173667983248005807576650894493773463552 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P06LogY) * q11EdgeS000G037082P06LogP6) / ((1 : Rat) - (q11EdgeS000G037082P06LogY ^ 2))))) = N3.frac (-1615581841247960290699882784834489548228756116770771912724437023824086937317489234869033160193394459219925922894474185819234462116808608934211) (135823674537685146893957681009171854180792322338844695121385468148371156581948592941244605170397873179586862173550482235917010594380102783467520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (135823674537685146893957681009171854180792322338844695121385468148371156581948592941244605170397873179586862173550482235917010594380102783467520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086510741088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (135823674537685146893957681009171854180792322338844695121385468148371156581948592941244605170397873179586862173550482235917010594380102783467520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1615581841247960290699882784834489548228756116770771912724437023824086937317489234869033160193394459219925922894474185819234462116808608934211 : Int) * 1086510741088 + (1 : Int) * 135823674537685146893957681009171854180792322338844695121385468148371156581948592941244605170397873179586862173550482235917010594380102783467520) * (135823674537685146893957681009171854180792322338844695121385468148371156581948592941244605170397873179586862173550482235917010594380102783467520 : Int) = (-1615581841122951241639147958121337877454417672239324303942742241159626994096459741541182112719586086631823973894198365571704842845300271311171 : Int) * 135823674537685146893957681009171854180792322338844695121385468148371156581948592941244605170397873179586862173550482235917010594380102783467520 * 1086510741088 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P06LogY) * q11EdgeS000G037082P06LogP6) / ((1 : Rat) - (q11EdgeS000G037082P06LogY ^ 2))))) + ((q11EdgeS000G037082P06LogUp - q11EdgeS000G037082P06LogDown) / q11EdgeS000G037082P06LogDown)) = N3.frac (-1615581841122951241639147958121337877454417672239324303942742241159626994096459741541182112719586086631823973894198365571704842845300271311171) (135823674537685146893957681009171854180792322338844695121385468148371156581948592941244605170397873179586862173550482235917010594380102783467520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G037082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (135823674537685146893957681009171854180792322338844695121385468148371156581948592941244605170397873179586862173550482235917010594380102783467520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12953154996651186646838920689503846567229492410549611580027148070180049570269450468182049290694987600287138192515419219581318911970148352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1615581841122951241639147958121337877454417672239324303942742241159626994096459741541182112719586086631823973894198365571704842845300271311171 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 135823674537685146893957681009171854180792322338844695121385468148371156581948592941244605170397873179586862173550482235917010594380102783467520) * (12953154996651186646838920689503846567229492410549611580027148070180049570269450468182049290694987600287138192515419219581318911970148352000000000000000000000 : Int) = (8824368974491609718426438841984329443989893637445680086310247321057865411301433292926421527787214309879123956533801842219420486060433844699787316759582857261 : Int) * 135823674537685146893957681009171854180792322338844695121385468148371156581948592941244605170397873179586862173550482235917010594380102783467520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P06LogY) * q11EdgeS000G037082P06LogP6) / ((1 : Rat) - (q11EdgeS000G037082P06LogY ^ 2))))) + ((q11EdgeS000G037082P06LogUp - q11EdgeS000G037082P06LogDown) / q11EdgeS000G037082P06LogDown)) + ((q11EdgeS000G037082P06LogK : Rat) * L2.hi)) = N3.frac (8824368974491609718426438841984329443989893637445680086310247321057865411301433292926421527787214309879123956533801842219420486060433844699787316759582857261) (12953154996651186646838920689503846567229492410549611580027148070180049570269450468182049290694987600287138192515419219581318911970148352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12953154996651186646838920689503846567229492410549611580027148070180049570269450468182049290694987600287138192515419219581318911970148352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749045023991 : Int) * 12953154996651186646838920689503846567229492410549611580027148070180049570269450468182049290694987600287138192515419219581318911970148352000000000000000000000 ≤ (8824368974479687926472726520933903180730993908495311022375332528542072769830936818169546481978797979155279673838832611811573092136258758772845730208452552659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 463848144443546918966212113520892841133589618130083827251829205808558994798892048030895460353925745616641723824733337837703649399816217227001968159447056384 rfl
  have hInt115 : (8824368974479687926472726520933903180730993908495311022375332528542072769830936818169546481978797979155279673838832611811573092136258758772845730208452552659 : Int) * 1099511627776 < ((749045023991 : Int)+1) * 12953154996651186646838920689503846567229492410549611580027148070180049570269450468182049290694987600287138192515419219581318911970148352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12489306852207639727872708575982953726095902792419527752775318864371490575470558420151153830341061854670496468690685881743615262570332134772998031840552943615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P06LogY) * q11EdgeS000G037082P06LogP6) / ((1 : Rat) - (q11EdgeS000G037082P06LogY ^ 2))))) + ((q11EdgeS000G037082P06LogK : Rat) * L2.lo))) = N3.frac (749045023991) 1099511627776 := root129_rdn_cert (749045023991 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12953154996651186646838920689503846567229492410549611580027148070180049570269450468182049290694987600287138192515419219581318911970148352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749045023993 : Int)-1) * 12953154996651186646838920689503846567229492410549611580027148070180049570269450468182049290694987600287138192515419219581318911970148352000000000000000000000 < (8824368974491609718426438841984329443989893637445680086310247321057865411301433292926421527787214309879123956533801842219420486060433844699787316759582857261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 618842024825413636308582318470989770889578610612051486125150545736850663330817043695251804534125747626230143275598576025625782985881507328273033787170881535 rfl
  have hInt119 : (8824368974491609718426438841984329443989893637445680086310247321057865411301433292926421527787214309879123956533801842219420486060433844699787316759582857261 : Int) * 1099511627776 ≤ (749045023993 : Int) * 12953154996651186646838920689503846567229492410549611580027148070180049570269450468182049290694987600287138192515419219581318911970148352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12334312971825773010530338371032856796339913799937560093901997524443198906938633424486797486160861852660908049239820643555693128984266844671726966212829118464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P06LogY) * q11EdgeS000G037082P06LogP6) / ((1 : Rat) - (q11EdgeS000G037082P06LogY ^ 2))))) + ((q11EdgeS000G037082P06LogUp - q11EdgeS000G037082P06LogDown) / q11EdgeS000G037082P06LogDown)) + ((q11EdgeS000G037082P06LogK : Rat) * L2.hi))) = N3.frac (749045023993) 1099511627776 := root129_rup_cert (749045023993 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G037082P06LogPositive.lo = N3.frac (749045023991) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G037082P06LogPositive.hi = N3.frac (749045023993) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749045023991 : Int) * 1099511627776 = (749045023991 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082P06LogY) * q11EdgeS000G037082P06LogP6) / ((1 : Rat) - (q11EdgeS000G037082P06LogY ^ 2))))) + ((q11EdgeS000G037082P06LogK : Rat) * L2.lo))) = q11EdgeS000G037082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749045023993 : Int) * 1099511627776 = (749045023993 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G037082P06LogY * q11EdgeS000G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082P06LogY) * q11EdgeS000G037082P06LogP6) / ((1 : Rat) - (q11EdgeS000G037082P06LogY ^ 2))))) + ((q11EdgeS000G037082P06LogUp - q11EdgeS000G037082P06LogDown) / q11EdgeS000G037082P06LogDown)) + ((q11EdgeS000G037082P06LogK : Rat) * L2.hi))) = q11EdgeS000G037082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G037082P06LogValue : QI := ⟨((749045023991 : Rat) / 1099511627776), ((749045023993 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082P06LogValue_exact : logI q11EdgeS000G037082P06LogArgument = q11EdgeS000G037082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G037082P06LogArgument q11EdgeS000G037082P06LogK q11EdgeS000G037082P06LogPositive q11EdgeS000G037082P06LogValue q11EdgeS000G037082P06LogK_exact q11EdgeS000G037082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P06LogArgument = N3.frac (3093163436004677625233173575987848606408161) (1565087686611913347569921368137354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565087686611913347569921368137354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565087686611913347569921368137354024999999 rfl
  have hInt7 : (0 : Int) * 1565087686611913347569921368137354025000000 < (3093163436004677625233173575987848606408161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3093163436004677625233173575987848606408160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G037082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082P06LogPositive.lo = N3.frac (749045023991) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G037082P06LogPositive.hi = N3.frac (749045023993) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G037082P06LogValue.lo = N3.frac (749045023991) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G037082P06LogValue.hi = N3.frac (749045023993) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749045023991 : Int) * 1099511627776 = (749045023991 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G037082P06LogPositive.lo = q11EdgeS000G037082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749045023993 : Int) * 1099511627776 = (749045023993 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G037082P06LogPositive.hi = q11EdgeS000G037082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G037082P06AtanMagnitude : Rat := ((1756809949656135136881 : Rat) / 82354336825000000000)
def q11EdgeS000G037082P06AtanReduced : Rat := ((82354336825000000000 : Rat) / 1756809949656135136881)
def q11EdgeS000G037082P06AtanRatio : Rat := ((82354336825000000000 : Rat) / 1756809949656135136881)
def q11EdgeS000G037082P06AtanDown : Rat := ((25771014945 : Rat) / 549755813888)
def q11EdgeS000G037082P06AtanUp : Rat := ((51542029891 : Rat) / 1099511627776)
def q11EdgeS000G037082P06AtanIndex : Nat := 0
theorem q11EdgeS000G037082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G037082P06AtanArgument = q11EdgeS000G037082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G037082P06AtanArgument = N3.frac (1756809949656135136881) (82354336825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (0 : Int) * 82354336825000000000 ≤ (1756809949656135136881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1756809949656135136881 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G037082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G037082P06AtanMagnitude = N3.frac (1756809949656135136881) (82354336825000000000) := rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1756809949656135136881 : Int) * 82354336825000000000 = (1756809949656135136881 : Int) * 82354336825000000000 := rfl
  have hBridge11 : q11EdgeS000G037082P06AtanArgument = q11EdgeS000G037082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G037082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G037082P06AtanMagnitude = q11EdgeS000G037082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G037082P06AtanMagnitude = N3.frac (1756809949656135136881) (82354336825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (1 : Int) * 82354336825000000000 < (1756809949656135136881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1674455612831135136880 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G037082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1756809949656135136881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1756809949656135136881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 82354336825000000000 * (1756809949656135136881 : Int) = (82354336825000000000 : Int) * 1 * (1756809949656135136881 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G037082P06AtanMagnitude) = N3.frac (82354336825000000000) (1756809949656135136881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G037082P06AtanReduced = N3.frac (82354336825000000000) (1756809949656135136881) := rfl
  have hInt14 : (1756809949656135136881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1756809949656135136881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (82354336825000000000 : Int) * 1756809949656135136881 = (82354336825000000000 : Int) * 1756809949656135136881 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G037082P06AtanMagnitude) = q11EdgeS000G037082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G037082P06AtanIndex_exact : atIdx q11EdgeS000G037082P06AtanReduced = q11EdgeS000G037082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G037082P06AtanReduced = N3.frac (82354336825000000000) (1756809949656135136881) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1756809949656135136881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1756809949656135136880 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (82354336825000000000 : Int) * 8 < (1 : Int) * 1756809949656135136881 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1097975255056135136880 rfl
  have hBridge13 : q11EdgeS000G037082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G037082P06AtanIndex]
theorem q11EdgeS000G037082P06AtanRatio_exact : (q11EdgeS000G037082P06AtanReduced - (q11EdgeS000G037082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G037082P06AtanReduced * ((q11EdgeS000G037082P06AtanIndex : Rat) / 4)) = q11EdgeS000G037082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G037082P06AtanReduced = N3.frac (82354336825000000000) (1756809949656135136881) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G037082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G037082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G037082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G037082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1756809949656135136881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1756809949656135136881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((82354336825000000000 : Int) * 1 - (0 : Int) * 1756809949656135136881) * (1756809949656135136881 : Int) = (82354336825000000000 : Int) * 1756809949656135136881 * 1 := rfl
  have hBridge16 : (q11EdgeS000G037082P06AtanReduced - ((q11EdgeS000G037082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (82354336825000000000) (1756809949656135136881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1756809949656135136881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82354336825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1756809949656135136881 * 1 := rfl
  have hBridge22 : (q11EdgeS000G037082P06AtanReduced * ((q11EdgeS000G037082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G037082P06AtanReduced * ((q11EdgeS000G037082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1756809949656135136881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1756809949656135136881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (82354336825000000000 : Int) * 1 * (1756809949656135136881 : Int) = (82354336825000000000 : Int) * 1756809949656135136881 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082P06AtanReduced - ((q11EdgeS000G037082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082P06AtanReduced * ((q11EdgeS000G037082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (82354336825000000000) (1756809949656135136881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G037082P06AtanRatio = N3.frac (82354336825000000000) (1756809949656135136881) := rfl
  have hInt35 : (1756809949656135136881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1756809949656135136881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (82354336825000000000 : Int) * 1756809949656135136881 = (82354336825000000000 : Int) * 1756809949656135136881 := rfl
  have hBridge38 : ((q11EdgeS000G037082P06AtanReduced - ((q11EdgeS000G037082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082P06AtanReduced * ((q11EdgeS000G037082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G037082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G037082P06AtanDown_exact : rdn q11EdgeS000G037082P06AtanRatio = q11EdgeS000G037082P06AtanDown := by
  have hBridge1 : q11EdgeS000G037082P06AtanRatio = N3.frac (82354336825000000000) (1756809949656135136881) := rfl
  have hInt2 : 0 < (1756809949656135136881 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51542029890 : Int) * 1756809949656135136881 ≤ (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 642817204200256626910 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 < ((51542029890 : Int)+1) * 1756809949656135136881 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1113992745455878509970 rfl
  have hBridge5 : (rdn q11EdgeS000G037082P06AtanRatio) = N3.frac (51542029890) 1099511627776 := root129_rdn_cert (51542029890 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082P06AtanDown = N3.frac (25771014945) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51542029890 : Int) * 549755813888 = (25771014945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G037082P06AtanRatio) = q11EdgeS000G037082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G037082P06AtanUp_exact : rup q11EdgeS000G037082P06AtanRatio = q11EdgeS000G037082P06AtanUp := by
  have hBridge1 : q11EdgeS000G037082P06AtanRatio = N3.frac (82354336825000000000) (1756809949656135136881) := rfl
  have hInt2 : 0 < (1756809949656135136881 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51542029891 : Int)-1) * 1756809949656135136881 < (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642817204200256626909 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 ≤ (51542029891 : Int) * 1756809949656135136881 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1113992745455878509971 rfl
  have hBridge5 : (rup q11EdgeS000G037082P06AtanRatio) = N3.frac (51542029891) 1099511627776 := root129_rup_cert (51542029891 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082P06AtanUp = N3.frac (51542029891) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51542029891 : Int) * 1099511627776 = (51542029891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G037082P06AtanRatio) = q11EdgeS000G037082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G037082P06AtanH0 : Rat := ((194031043785184840231999616897908531810808559118357272481783254090326323886354325947569025360378314894849167929738537273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS000G037082P06AtanH1 : Rat := ((641619098796629174209444355801945624664865873268142746667747414777830267797398243374630212664597 : Rat) / (231 * 2 ^ 312))
def q11EdgeS000G037082P06AtanH2 : Rat := ((2122406960287657877276986386929125961733988088415125564820995108675259293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G037082P06AtanH3 : Rat := ((1003068144491723402198587163847260254054366420871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G037082P06AtanH4 : Rat := ((3318568697038571510264759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G037082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082P06AtanP1 : Rat := ((664145211295413353025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G037082P06AtanP2 : Rat := ((441088861686629248441281275695473276650625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G037082P06AtanP3 : Rat := ((292947055244919737697633777049193927546339913376519572711890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G037082P06AtanP4 : Rat := ((194559383904006347719961291369325346076780302557103498941314137628906776818312890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G037082P06AtanP5 : Rat := ((129215683132431739513373790679150889704432670359091541127885280707046478086119997513203699118111337890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G037082P06AtanP6 : Rat := ((85817977176670056799774268824053634278270619778430703706828310696478893476524984755664039214658734891175941378413261962890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G037082P06AtanH6_exact : hsum (-q11EdgeS000G037082P06AtanDown ^ 2) 6 0 = q11EdgeS000G037082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G037082P06AtanDown = N3.frac (25771014945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25771014945 : Int) * (25771014945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664145211295413353025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P06AtanDown ^ 2) = (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) := pow_two q11EdgeS000G037082P06AtanDown
  have hBridge8 : (q11EdgeS000G037082P06AtanDown ^ 2) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P06AtanDown ^ 2)) = N3.frac (-664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G037082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G037082P06AtanH5_exact : hsum (-q11EdgeS000G037082P06AtanDown ^ 2) 5 1 = q11EdgeS000G037082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G037082P06AtanDown = N3.frac (25771014945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25771014945 : Int) * (25771014945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664145211295413353025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P06AtanDown ^ 2) = (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) := pow_two q11EdgeS000G037082P06AtanDown
  have hBridge8 : (q11EdgeS000G037082P06AtanDown ^ 2) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P06AtanDown ^ 2)) = N3.frac (-664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-664145211295413353025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P06AtanDown ^ 2)) * q11EdgeS000G037082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082P06AtanDown ^ 2)) * q11EdgeS000G037082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082P06AtanDown ^ 2)) * q11EdgeS000G037082P06AtanH6)) = q11EdgeS000G037082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P06AtanDown ^ 2) 5 0 q11EdgeS000G037082P06AtanH6 q11EdgeS000G037082P06AtanH5 q11EdgeS000G037082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cd6d7adc4e86fa26 : q11EdgeS000G037082P06AtanH4 = N3.frac (3318568697038571510264759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G037082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P06AtanH4_exact : hsum (-q11EdgeS000G037082P06AtanDown ^ 2) 4 2 = q11EdgeS000G037082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G037082P06AtanDown = N3.frac (25771014945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25771014945 : Int) * (25771014945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664145211295413353025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P06AtanDown ^ 2) = (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) := pow_two q11EdgeS000G037082P06AtanDown
  have hBridge8 : (q11EdgeS000G037082P06AtanDown ^ 2) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P06AtanDown ^ 2)) = N3.frac (-664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P06AtanH4 = N3.frac (3318568697038571510264759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cd6d7adc4e86fa26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-664145211295413353025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-664145211295413353025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P06AtanDown ^ 2)) * q11EdgeS000G037082P06AtanH5) = N3.frac (-664145211295413353025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-664145211295413353025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318568697038571510264759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082P06AtanDown ^ 2)) * q11EdgeS000G037082P06AtanH5)) = N3.frac (3318568697038571510264759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318568697038571510264759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318568697038571510264759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082P06AtanDown ^ 2)) * q11EdgeS000G037082P06AtanH5)) = q11EdgeS000G037082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P06AtanDown ^ 2) 4 1 q11EdgeS000G037082P06AtanH5 q11EdgeS000G037082P06AtanH4 q11EdgeS000G037082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_29609980ef6f4060 : q11EdgeS000G037082P06AtanH3 = N3.frac (1003068144491723402198587163847260254054366420871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G037082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P06AtanH3_exact : hsum (-q11EdgeS000G037082P06AtanDown ^ 2) 3 3 = q11EdgeS000G037082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G037082P06AtanDown = N3.frac (25771014945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25771014945 : Int) * (25771014945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664145211295413353025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P06AtanDown ^ 2) = (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) := pow_two q11EdgeS000G037082P06AtanDown
  have hBridge8 : (q11EdgeS000G037082P06AtanDown ^ 2) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P06AtanDown ^ 2)) = N3.frac (-664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P06AtanH3 = N3.frac (1003068144491723402198587163847260254054366420871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_29609980ef6f4060
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P06AtanH4 = N3.frac (3318568697038571510264759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cd6d7adc4e86fa26
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-664145211295413353025 : Int) * (3318568697038571510264759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-244890167610336295206594092169188851298171775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P06AtanDown ^ 2)) * q11EdgeS000G037082P06AtanH4) = N3.frac (-244890167610336295206594092169188851298171775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-244890167610336295206594092169188851298171775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003068144491723402198587163847260254054366420871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082P06AtanDown ^ 2)) * q11EdgeS000G037082P06AtanH4)) = N3.frac (1003068144491723402198587163847260254054366420871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003068144491723402198587163847260254054366420871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003068144491723402198587163847260254054366420871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082P06AtanDown ^ 2)) * q11EdgeS000G037082P06AtanH4)) = q11EdgeS000G037082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P06AtanDown ^ 2) 3 2 q11EdgeS000G037082P06AtanH4 q11EdgeS000G037082P06AtanH3 q11EdgeS000G037082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9695dc421029c1b5 : q11EdgeS000G037082P06AtanH2 = N3.frac (2122406960287657877276986386929125961733988088415125564820995108675259293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G037082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P06AtanH2_exact : hsum (-q11EdgeS000G037082P06AtanDown ^ 2) 2 4 = q11EdgeS000G037082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G037082P06AtanDown = N3.frac (25771014945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25771014945 : Int) * (25771014945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664145211295413353025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P06AtanDown ^ 2) = (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) := pow_two q11EdgeS000G037082P06AtanDown
  have hBridge8 : (q11EdgeS000G037082P06AtanDown ^ 2) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P06AtanDown ^ 2)) = N3.frac (-664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P06AtanH2 = N3.frac (2122406960287657877276986386929125961733988088415125564820995108675259293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9695dc421029c1b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P06AtanH3 = N3.frac (1003068144491723402198587163847260254054366420871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_29609980ef6f4060
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-664145211295413353025 : Int) * (1003068144491723402198587163847260254054366420871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-666182904767153850583683730439575524190695002670698833812470450984775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P06AtanDown ^ 2)) * q11EdgeS000G037082P06AtanH3) = N3.frac (-666182904767153850583683730439575524190695002670698833812470450984775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-666182904767153850583683730439575524190695002670698833812470450984775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2122406960287657877276986386929125961733988088415125564820995108675259293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082P06AtanDown ^ 2)) * q11EdgeS000G037082P06AtanH3)) = N3.frac (2122406960287657877276986386929125961733988088415125564820995108675259293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2122406960287657877276986386929125961733988088415125564820995108675259293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2122406960287657877276986386929125961733988088415125564820995108675259293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082P06AtanDown ^ 2)) * q11EdgeS000G037082P06AtanH3)) = q11EdgeS000G037082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P06AtanDown ^ 2) 2 3 q11EdgeS000G037082P06AtanH3 q11EdgeS000G037082P06AtanH2 q11EdgeS000G037082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_de2fc8cfb1671d1a : q11EdgeS000G037082P06AtanH1 = N3.frac (641619098796629174209444355801945624664865873268142746667747414777830267797398243374630212664597) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G037082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P06AtanH1_exact : hsum (-q11EdgeS000G037082P06AtanDown ^ 2) 1 5 = q11EdgeS000G037082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G037082P06AtanDown = N3.frac (25771014945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25771014945 : Int) * (25771014945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664145211295413353025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P06AtanDown ^ 2) = (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) := pow_two q11EdgeS000G037082P06AtanDown
  have hBridge8 : (q11EdgeS000G037082P06AtanDown ^ 2) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P06AtanDown ^ 2)) = N3.frac (-664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P06AtanH1 = N3.frac (641619098796629174209444355801945624664865873268142746667747414777830267797398243374630212664597) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_de2fc8cfb1671d1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P06AtanH2 = N3.frac (2122406960287657877276986386929125961733988088415125564820995108675259293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9695dc421029c1b5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-664145211295413353025 : Int) * (2122406960287657877276986386929125961733988088415125564820995108675259293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-281917283819020503644422252288324101826282115648073097628731274982253032520015687321284182265 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P06AtanDown ^ 2)) * q11EdgeS000G037082P06AtanH2) = N3.frac (-281917283819020503644422252288324101826282115648073097628731274982253032520015687321284182265) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-281917283819020503644422252288324101826282115648073097628731274982253032520015687321284182265 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (641619098796629174209444355801945624664865873268142746667747414777830267797398243374630212664597 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082P06AtanDown ^ 2)) * q11EdgeS000G037082P06AtanH2)) = N3.frac (641619098796629174209444355801945624664865873268142746667747414777830267797398243374630212664597) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (641619098796629174209444355801945624664865873268142746667747414777830267797398243374630212664597 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (641619098796629174209444355801945624664865873268142746667747414777830267797398243374630212664597 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082P06AtanDown ^ 2)) * q11EdgeS000G037082P06AtanH2)) = q11EdgeS000G037082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P06AtanDown ^ 2) 1 4 q11EdgeS000G037082P06AtanH2 q11EdgeS000G037082P06AtanH1 q11EdgeS000G037082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e0061007799414e3 : q11EdgeS000G037082P06AtanH0 = N3.frac (194031043785184840231999616897908531810808559118357272481783254090326323886354325947569025360378314894849167929738537273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G037082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P06AtanH0_exact : hsum (-q11EdgeS000G037082P06AtanDown ^ 2) 0 6 = q11EdgeS000G037082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G037082P06AtanDown = N3.frac (25771014945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25771014945 : Int) * (25771014945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664145211295413353025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P06AtanDown ^ 2) = (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) := pow_two q11EdgeS000G037082P06AtanDown
  have hBridge8 : (q11EdgeS000G037082P06AtanDown ^ 2) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P06AtanDown ^ 2)) = N3.frac (-664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P06AtanH0 = N3.frac (194031043785184840231999616897908531810808559118357272481783254090326323886354325947569025360378314894849167929738537273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e0061007799414e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P06AtanH1 = N3.frac (641619098796629174209444355801945624664865873268142746667747414777830267797398243374630212664597) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_de2fc8cfb1671d1a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-664145211295413353025 : Int) * (641619098796629174209444355801945624664865873268142746667747414777830267797398243374630212664597 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-142042750647153326111492715599197020624396006496448697865935805796593003583927945480478743694549383045894806493451975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P06AtanDown ^ 2)) * q11EdgeS000G037082P06AtanH1) = N3.frac (-142042750647153326111492715599197020624396006496448697865935805796593003583927945480478743694549383045894806493451975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-142042750647153326111492715599197020624396006496448697865935805796593003583927945480478743694549383045894806493451975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194031043785184840231999616897908531810808559118357272481783254090326323886354325947569025360378314894849167929738537273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082P06AtanDown ^ 2)) * q11EdgeS000G037082P06AtanH1)) = N3.frac (194031043785184840231999616897908531810808559118357272481783254090326323886354325947569025360378314894849167929738537273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194031043785184840231999616897908531810808559118357272481783254090326323886354325947569025360378314894849167929738537273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194031043785184840231999616897908531810808559118357272481783254090326323886354325947569025360378314894849167929738537273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082P06AtanDown ^ 2)) * q11EdgeS000G037082P06AtanH1)) = q11EdgeS000G037082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P06AtanDown ^ 2) 0 5 q11EdgeS000G037082P06AtanH1 q11EdgeS000G037082P06AtanH0 q11EdgeS000G037082P06AtanH1_exact hBridge33
theorem q11EdgeS000G037082P06AtanP0_exact : (q11EdgeS000G037082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G037082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G037082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_630f037dd507a737 : q11EdgeS000G037082P06AtanP1 = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G037082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P06AtanP1_exact : (q11EdgeS000G037082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G037082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G037082P06AtanP1 = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_630f037dd507a737
  have hBridge2 : q11EdgeS000G037082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082P06AtanDown = N3.frac (25771014945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25771014945 : Int) * (25771014945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664145211295413353025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P06AtanDown ^ 2) = (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) := pow_two q11EdgeS000G037082P06AtanDown
  have hBridge10 : (q11EdgeS000G037082P06AtanDown ^ 2) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (664145211295413353025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664145211295413353025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P06AtanP0 * (q11EdgeS000G037082P06AtanDown ^ 2)) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (664145211295413353025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (664145211295413353025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P06AtanP0 * (q11EdgeS000G037082P06AtanDown ^ 2)) = q11EdgeS000G037082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P06AtanDown ^ 2) 0 q11EdgeS000G037082P06AtanP0 q11EdgeS000G037082P06AtanP1 q11EdgeS000G037082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_803941da5d3cf217 : q11EdgeS000G037082P06AtanP2 = N3.frac (441088861686629248441281275695473276650625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G037082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P06AtanP2_exact : (q11EdgeS000G037082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G037082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G037082P06AtanP2 = N3.frac (441088861686629248441281275695473276650625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_803941da5d3cf217
  have hBridge2 : q11EdgeS000G037082P06AtanP1 = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_630f037dd507a737
  have hBridge3 : q11EdgeS000G037082P06AtanDown = N3.frac (25771014945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25771014945 : Int) * (25771014945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664145211295413353025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P06AtanDown ^ 2) = (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) := pow_two q11EdgeS000G037082P06AtanDown
  have hBridge10 : (q11EdgeS000G037082P06AtanDown ^ 2) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (664145211295413353025 : Int) * (664145211295413353025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (441088861686629248441281275695473276650625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P06AtanP1 * (q11EdgeS000G037082P06AtanDown ^ 2)) = N3.frac (441088861686629248441281275695473276650625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (441088861686629248441281275695473276650625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (441088861686629248441281275695473276650625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P06AtanP1 * (q11EdgeS000G037082P06AtanDown ^ 2)) = q11EdgeS000G037082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P06AtanDown ^ 2) 1 q11EdgeS000G037082P06AtanP1 q11EdgeS000G037082P06AtanP2 q11EdgeS000G037082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_22adff093dc2dba2 : q11EdgeS000G037082P06AtanP3 = N3.frac (292947055244919737697633777049193927546339913376519572711890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G037082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P06AtanP3_exact : (q11EdgeS000G037082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G037082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G037082P06AtanP3 = N3.frac (292947055244919737697633777049193927546339913376519572711890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_22adff093dc2dba2
  have hBridge2 : q11EdgeS000G037082P06AtanP2 = N3.frac (441088861686629248441281275695473276650625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_803941da5d3cf217
  have hBridge3 : q11EdgeS000G037082P06AtanDown = N3.frac (25771014945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25771014945 : Int) * (25771014945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664145211295413353025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P06AtanDown ^ 2) = (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) := pow_two q11EdgeS000G037082P06AtanDown
  have hBridge10 : (q11EdgeS000G037082P06AtanDown ^ 2) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (441088861686629248441281275695473276650625 : Int) * (664145211295413353025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (292947055244919737697633777049193927546339913376519572711890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P06AtanP2 * (q11EdgeS000G037082P06AtanDown ^ 2)) = N3.frac (292947055244919737697633777049193927546339913376519572711890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (292947055244919737697633777049193927546339913376519572711890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (292947055244919737697633777049193927546339913376519572711890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P06AtanP2 * (q11EdgeS000G037082P06AtanDown ^ 2)) = q11EdgeS000G037082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P06AtanDown ^ 2) 2 q11EdgeS000G037082P06AtanP2 q11EdgeS000G037082P06AtanP3 q11EdgeS000G037082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_daea55f9958136f5 : q11EdgeS000G037082P06AtanP4 = N3.frac (194559383904006347719961291369325346076780302557103498941314137628906776818312890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G037082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P06AtanP4_exact : (q11EdgeS000G037082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G037082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G037082P06AtanP4 = N3.frac (194559383904006347719961291369325346076780302557103498941314137628906776818312890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_daea55f9958136f5
  have hBridge2 : q11EdgeS000G037082P06AtanP3 = N3.frac (292947055244919737697633777049193927546339913376519572711890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_22adff093dc2dba2
  have hBridge3 : q11EdgeS000G037082P06AtanDown = N3.frac (25771014945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25771014945 : Int) * (25771014945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664145211295413353025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P06AtanDown ^ 2) = (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) := pow_two q11EdgeS000G037082P06AtanDown
  have hBridge10 : (q11EdgeS000G037082P06AtanDown ^ 2) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (292947055244919737697633777049193927546339913376519572711890625 : Int) * (664145211295413353025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (194559383904006347719961291369325346076780302557103498941314137628906776818312890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P06AtanP3 * (q11EdgeS000G037082P06AtanDown ^ 2)) = N3.frac (194559383904006347719961291369325346076780302557103498941314137628906776818312890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194559383904006347719961291369325346076780302557103498941314137628906776818312890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (194559383904006347719961291369325346076780302557103498941314137628906776818312890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P06AtanP3 * (q11EdgeS000G037082P06AtanDown ^ 2)) = q11EdgeS000G037082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P06AtanDown ^ 2) 3 q11EdgeS000G037082P06AtanP3 q11EdgeS000G037082P06AtanP4 q11EdgeS000G037082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_916cbba71f9fc76a : q11EdgeS000G037082P06AtanP5 = N3.frac (129215683132431739513373790679150889704432670359091541127885280707046478086119997513203699118111337890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G037082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P06AtanP5_exact : (q11EdgeS000G037082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G037082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G037082P06AtanP5 = N3.frac (129215683132431739513373790679150889704432670359091541127885280707046478086119997513203699118111337890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_916cbba71f9fc76a
  have hBridge2 : q11EdgeS000G037082P06AtanP4 = N3.frac (194559383904006347719961291369325346076780302557103498941314137628906776818312890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_daea55f9958136f5
  have hBridge3 : q11EdgeS000G037082P06AtanDown = N3.frac (25771014945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25771014945 : Int) * (25771014945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664145211295413353025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P06AtanDown ^ 2) = (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) := pow_two q11EdgeS000G037082P06AtanDown
  have hBridge10 : (q11EdgeS000G037082P06AtanDown ^ 2) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194559383904006347719961291369325346076780302557103498941314137628906776818312890625 : Int) * (664145211295413353025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (129215683132431739513373790679150889704432670359091541127885280707046478086119997513203699118111337890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P06AtanP4 * (q11EdgeS000G037082P06AtanDown ^ 2)) = N3.frac (129215683132431739513373790679150889704432670359091541127885280707046478086119997513203699118111337890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129215683132431739513373790679150889704432670359091541127885280707046478086119997513203699118111337890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (129215683132431739513373790679150889704432670359091541127885280707046478086119997513203699118111337890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P06AtanP4 * (q11EdgeS000G037082P06AtanDown ^ 2)) = q11EdgeS000G037082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P06AtanDown ^ 2) 4 q11EdgeS000G037082P06AtanP4 q11EdgeS000G037082P06AtanP5 q11EdgeS000G037082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1b77edf5f3c9fc2e : q11EdgeS000G037082P06AtanP6 = N3.frac (85817977176670056799774268824053634278270619778430703706828310696478893476524984755664039214658734891175941378413261962890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G037082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P06AtanP6_exact : (q11EdgeS000G037082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G037082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G037082P06AtanP6 = N3.frac (85817977176670056799774268824053634278270619778430703706828310696478893476524984755664039214658734891175941378413261962890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1b77edf5f3c9fc2e
  have hBridge2 : q11EdgeS000G037082P06AtanP5 = N3.frac (129215683132431739513373790679150889704432670359091541127885280707046478086119997513203699118111337890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_916cbba71f9fc76a
  have hBridge3 : q11EdgeS000G037082P06AtanDown = N3.frac (25771014945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25771014945 : Int) * (25771014945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664145211295413353025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P06AtanDown ^ 2) = (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanDown) := pow_two q11EdgeS000G037082P06AtanDown
  have hBridge10 : (q11EdgeS000G037082P06AtanDown ^ 2) = N3.frac (664145211295413353025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129215683132431739513373790679150889704432670359091541127885280707046478086119997513203699118111337890625 : Int) * (664145211295413353025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (85817977176670056799774268824053634278270619778430703706828310696478893476524984755664039214658734891175941378413261962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P06AtanP5 * (q11EdgeS000G037082P06AtanDown ^ 2)) = N3.frac (85817977176670056799774268824053634278270619778430703706828310696478893476524984755664039214658734891175941378413261962890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85817977176670056799774268824053634278270619778430703706828310696478893476524984755664039214658734891175941378413261962890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (85817977176670056799774268824053634278270619778430703706828310696478893476524984755664039214658734891175941378413261962890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P06AtanP5 * (q11EdgeS000G037082P06AtanDown ^ 2)) = q11EdgeS000G037082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P06AtanDown ^ 2) 5 q11EdgeS000G037082P06AtanP5 q11EdgeS000G037082P06AtanP6 q11EdgeS000G037082P06AtanP5_exact hBridge19
def q11EdgeS000G037082P06AtanSeries : QI := ⟨((1511271194373342210590200707416427405436860028611847608441848363669906337347426772187843244458120101422228253376287140570661092122221616549846483478941215 : Rat) / (77 * 2 ^ 507)), ((1511271194402684844012777629378060392290839682385933141636672596570674790602397405290832910406264622305608561217715990963215446480548760297034864578621921 : Rat) / (77 * 2 ^ 507))⟩
def q11EdgeS000G037082P06AtanShifted : QI := ⟨((1511271194373342210590200707416427405436860028611847608441848363669906337347426772187843244458120101422228253376287140570661092122221616549846483478941215 : Rat) / (77 * 2 ^ 507)), ((1511271194402684844012777629378060392290839682385933141636672596570674790602397405290832910406264622305608561217715990963215446480548760297034864578621921 : Rat) / (77 * 2 ^ 507))⟩
def q11EdgeS000G037082P06AtanPositive : QI := ⟨((4688892815044413743731168588896131058290193474213216260965283370897848211574393970659676308993509244650517215723035780773262669424291114700729407995848909152864097082863 : Rat) / (7343292236328125 * 2 ^ 507)), ((4688892815047212075333636088735795027159233929271671691894091616836127428920652823782651385615038526547873998444674403749274904126604852955898571461564502316322733351441 : Rat) / (7343292236328125 * 2 ^ 507))⟩
def q11EdgeS000G037082P06AtanValue : QI := ⟨((837802250323 : Rat) / 549755813888), ((209450562581 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_7f756c8532376618 : q11EdgeS000G037082P06AtanSeries.lo = N3.frac (1511271194373342210590200707416427405436860028611847608441848363669906337347426772187843244458120101422228253376287140570661092122221616549846483478941215) (((77 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0048b0444ad92751 : q11EdgeS000G037082P06AtanSeries.hi = N3.frac (1511271194402684844012777629378060392290839682385933141636672596570674790602397405290832910406264622305608561217715990963215446480548760297034864578621921) (((77 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P06AtanSeries_exact : atser q11EdgeS000G037082P06AtanRatio = q11EdgeS000G037082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G037082P06AtanRatio q11EdgeS000G037082P06AtanDown q11EdgeS000G037082P06AtanUp q11EdgeS000G037082P06AtanH0 q11EdgeS000G037082P06AtanP6 q11EdgeS000G037082P06AtanSeries
    q11EdgeS000G037082P06AtanDown_exact q11EdgeS000G037082P06AtanUp_exact q11EdgeS000G037082P06AtanH0_exact q11EdgeS000G037082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P06AtanDown = N3.frac (25771014945) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G037082P06AtanUp = N3.frac (51542029891) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G037082P06AtanH0 = N3.frac (194031043785184840231999616897908531810808559118357272481783254090326323886354325947569025360378314894849167929738537273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e0061007799414e3
  have hBridge7 : q11EdgeS000G037082P06AtanP6 = N3.frac (85817977176670056799774268824053634278270619778430703706828310696478893476524984755664039214658734891175941378413261962890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1b77edf5f3c9fc2e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (25771014945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25771014945 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G037082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (25771014945 : Int) * (194031043785184840231999616897908531810808559118357272481783254090326323886354325947569025360378314894849167929738537273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (5000376929181947887206299394310275312539355289573101292977473481412532072802147815560202638981393564009074010238106554004922544985 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanH0) = N3.frac (5000376929181947887206299394310275312539355289573101292977473481412532072802147815560202638981393564009074010238106554004922544985) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25771014945 : Int) * (85817977176670056799774268824053634278270619778430703706828310696478893476524984755664039214658734891175941378413261962890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2211616372369632939120981554491133784466876431064350253875539293508060922660588388804115128000036319955288133887532074431854332275390625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanP6) = N3.frac (2211616372369632939120981554491133784466876431064350253875539293508060922660588388804115128000036319955288133887532074431854332275390625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2211616372369632939120981554491133784466876431064350253875539293508060922660588388804115128000036319955288133887532074431854332275390625 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (170124336336125610701613965730087214189759725466488481067349176423696994050814491446470394461541255381176010299040928802450333251953125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanP6) / (13 : Rat)) = N3.frac (170124336336125610701613965730087214189759725466488481067349176423696994050814491446470394461541255381176010299040928802450333251953125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : ((5000376929181947887206299394310275312539355289573101292977473481412532072802147815560202638981393564009074010238106554004922544985 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (170124336336125610701613965730087214189759725466488481067349176423696994050814491446470394461541255381176010299040928802450333251953125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((77 * 2 ^ 507 : Nat) : Int) : Int) = (1511271194373342210590200707416427405436860028611847608441848363669906337347426772187843244458120101422228253376287140570661092122221616549846483478941215 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanH0) - ((q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanP6) / (13 : Rat))) = N3.frac (1511271194373342210590200707416427405436860028611847608441848363669906337347426772187843244458120101422228253376287140570661092122221616549846483478941215) (((77 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt37 : ((5000376929181947887206299394310275312539355289573101292977473481412532072802147815560202638981393564009074010238106554004922544985 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (170124336336125610701613965730087214189759725466488481067349176423696994050814491446470394461541255381176010299040928802450333251953125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((77 * 2 ^ 507 : Nat) : Int) : Int) = (1511271194373342236789348503179771453485410751045278593664846085509132421719199941437180328283551784178669000453640469271766678174524652127197804279722465 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanH0) + ((q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanP6) / (13 : Rat))) = N3.frac (1511271194373342236789348503179771453485410751045278593664846085509132421719199941437180328283551784178669000453640469271766678174524652127197804279722465) (((77 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51542029891 : Int) * 549755813888 - (25771014945 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G037082P06AtanUp - q11EdgeS000G037082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt47 : ((1511271194373342236789348503179771453485410751045278593664846085509132421719199941437180328283551784178669000453640469271766678174524652127197804279722465 : Int) * 1099511627776 + (1 : Int) * ((77 * 2 ^ 507 : Nat) : Int)) * (((77 * 2 ^ 507 : Nat) : Int) : Int) = (1511271194402684844012777629378060392290839682385933141636672596570674790602397405290832910406264622305608561217715990963215446480548760297034864578621921 : Int) * ((77 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanH0) + ((q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G037082P06AtanUp - q11EdgeS000G037082P06AtanDown)) = N3.frac (1511271194402684844012777629378060392290839682385933141636672596570674790602397405290832910406264622305608561217715990963215446480548760297034864578621921) (((77 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G037082P06AtanSeries.lo = N3.frac (1511271194373342210590200707416427405436860028611847608441848363669906337347426772187843244458120101422228253376287140570661092122221616549846483478941215) (((77 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f756c8532376618
  have hBridge52 : q11EdgeS000G037082P06AtanSeries.hi = N3.frac (1511271194402684844012777629378060392290839682385933141636672596570674790602397405290832910406264622305608561217715990963215446480548760297034864578621921) (((77 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0048b0444ad92751
  have hInt53 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt54 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt55 : (1511271194373342210590200707416427405436860028611847608441848363669906337347426772187843244458120101422228253376287140570661092122221616549846483478941215 : Int) * ((77 * 2 ^ 507 : Nat) : Int) = (1511271194373342210590200707416427405436860028611847608441848363669906337347426772187843244458120101422228253376287140570661092122221616549846483478941215 : Int) * ((77 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanH0) - ((q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanP6) / (13 : Rat))) = q11EdgeS000G037082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt58 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt59 : (1511271194402684844012777629378060392290839682385933141636672596570674790602397405290832910406264622305608561217715990963215446480548760297034864578621921 : Int) * ((77 * 2 ^ 507 : Nat) : Int) = (1511271194402684844012777629378060392290839682385933141636672596570674790602397405290832910406264622305608561217715990963215446480548760297034864578621921 : Int) * ((77 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanH0) + ((q11EdgeS000G037082P06AtanDown * q11EdgeS000G037082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G037082P06AtanUp - q11EdgeS000G037082P06AtanDown)) = q11EdgeS000G037082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e18136be5a2d187d : q11EdgeS000G037082P06AtanShifted.lo = N3.frac (1511271194373342210590200707416427405436860028611847608441848363669906337347426772187843244458120101422228253376287140570661092122221616549846483478941215) (((77 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5bd95c75f4b5ec47 : q11EdgeS000G037082P06AtanShifted.hi = N3.frac (1511271194402684844012777629378060392290839682385933141636672596570674790602397405290832910406264622305608561217715990963215446480548760297034864578621921) (((77 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P06AtanShifted_exact : atanS q11EdgeS000G037082P06AtanReduced = q11EdgeS000G037082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G037082P06AtanReduced q11EdgeS000G037082P06AtanRatio q11EdgeS000G037082P06AtanIndex q11EdgeS000G037082P06AtanSeries q11EdgeS000G037082P06AtanShifted
    q11EdgeS000G037082P06AtanIndex_exact q11EdgeS000G037082P06AtanRatio_exact q11EdgeS000G037082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P06AtanSeries.lo = N3.frac (1511271194373342210590200707416427405436860028611847608441848363669906337347426772187843244458120101422228253376287140570661092122221616549846483478941215) (((77 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f756c8532376618
  have hBridge5 : q11EdgeS000G037082P06AtanSeries.hi = N3.frac (1511271194402684844012777629378060392290839682385933141636672596570674790602397405290832910406264622305608561217715990963215446480548760297034864578621921) (((77 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0048b0444ad92751
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt8 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt9 : ((0 : Int) * ((77 * 2 ^ 507 : Nat) : Int) + (1511271194373342210590200707416427405436860028611847608441848363669906337347426772187843244458120101422228253376287140570661092122221616549846483478941215 : Int) * 1) * (((77 * 2 ^ 507 : Nat) : Int) : Int) = (1511271194373342210590200707416427405436860028611847608441848363669906337347426772187843244458120101422228253376287140570661092122221616549846483478941215 : Int) * 1 * ((77 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G037082P06AtanSeries.lo) = N3.frac (1511271194373342210590200707416427405436860028611847608441848363669906337347426772187843244458120101422228253376287140570661092122221616549846483478941215) (((77 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : ((0 : Int) * ((77 * 2 ^ 507 : Nat) : Int) + (1511271194402684844012777629378060392290839682385933141636672596570674790602397405290832910406264622305608561217715990963215446480548760297034864578621921 : Int) * 1) * (((77 * 2 ^ 507 : Nat) : Int) : Int) = (1511271194402684844012777629378060392290839682385933141636672596570674790602397405290832910406264622305608561217715990963215446480548760297034864578621921 : Int) * 1 * ((77 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G037082P06AtanSeries.hi) = N3.frac (1511271194402684844012777629378060392290839682385933141636672596570674790602397405290832910406264622305608561217715990963215446480548760297034864578621921) (((77 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G037082P06AtanShifted.lo = N3.frac (1511271194373342210590200707416427405436860028611847608441848363669906337347426772187843244458120101422228253376287140570661092122221616549846483478941215) (((77 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e18136be5a2d187d
  have hBridge17 : q11EdgeS000G037082P06AtanShifted.hi = N3.frac (1511271194402684844012777629378060392290839682385933141636672596570674790602397405290832910406264622305608561217715990963215446480548760297034864578621921) (((77 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5bd95c75f4b5ec47
  have hInt18 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : (1511271194373342210590200707416427405436860028611847608441848363669906337347426772187843244458120101422228253376287140570661092122221616549846483478941215 : Int) * ((77 * 2 ^ 507 : Nat) : Int) = (1511271194373342210590200707416427405436860028611847608441848363669906337347426772187843244458120101422228253376287140570661092122221616549846483478941215 : Int) * ((77 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G037082P06AtanSeries.lo) = q11EdgeS000G037082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (1511271194402684844012777629378060392290839682385933141636672596570674790602397405290832910406264622305608561217715990963215446480548760297034864578621921 : Int) * ((77 * 2 ^ 507 : Nat) : Int) = (1511271194402684844012777629378060392290839682385933141636672596570674790602397405290832910406264622305608561217715990963215446480548760297034864578621921 : Int) * ((77 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G037082P06AtanSeries.hi) = q11EdgeS000G037082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G037082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_207a87ad50b4d7ed : q11EdgeS000G037082P06AtanPositive.lo = N3.frac (4688892815044413743731168588896131058290193474213216260965283370897848211574393970659676308993509244650517215723035780773262669424291114700729407995848909152864097082863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e3d1e79d703909f : q11EdgeS000G037082P06AtanPositive.hi = N3.frac (4688892815047212075333636088735795027159233929271671691894091616836127428920652823782651385615038526547873998444674403749274904126604852955898571461564502316322733351441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P06AtanPositive_exact : atanP q11EdgeS000G037082P06AtanMagnitude = q11EdgeS000G037082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G037082P06AtanMagnitude q11EdgeS000G037082P06AtanReduced q11EdgeS000G037082P06AtanShifted q11EdgeS000G037082P06AtanPositive
    q11EdgeS000G037082P06AtanReduced_exact q11EdgeS000G037082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P06AtanMagnitude = N3.frac (1756809949656135136881) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (1 : Int) * 82354336825000000000 < (1756809949656135136881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1674455612831135136880 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G037082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G037082P06AtanShifted.lo = N3.frac (1511271194373342210590200707416427405436860028611847608441848363669906337347426772187843244458120101422228253376287140570661092122221616549846483478941215) (((77 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e18136be5a2d187d
  have hBridge24 : q11EdgeS000G037082P06AtanShifted.hi = N3.frac (1511271194402684844012777629378060392290839682385933141636672596570674790602397405290832910406264622305608561217715990963215446480548760297034864578621921) (((77 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5bd95c75f4b5ec47
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((77 * 2 ^ 507 : Nat) : Int) - (1511271194402684844012777629378060392290839682385933141636672596570674790602397405290832910406264622305608561217715990963215446480548760297034864578621921 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4688892815044413743731168588896131058290193474213216260965283370897848211574393970659676308993509244650517215723035780773262669424291114700729407995848909152864097082863 : Int) * 100000000000000000000 * ((77 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082P06AtanShifted.hi) = N3.frac (4688892815044413743731168588896131058290193474213216260965283370897848211574393970659676308993509244650517215723035780773262669424291114700729407995848909152864097082863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt42 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((77 * 2 ^ 507 : Nat) : Int) - (1511271194373342210590200707416427405436860028611847608441848363669906337347426772187843244458120101422228253376287140570661092122221616549846483478941215 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4688892815047212075333636088735795027159233929271671691894091616836127428920652823782651385615038526547873998444674403749274904126604852955898571461564502316322733351441 : Int) * 200000000000000000000 * ((77 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082P06AtanShifted.lo) = N3.frac (4688892815047212075333636088735795027159233929271671691894091616836127428920652823782651385615038526547873998444674403749274904126604852955898571461564502316322733351441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G037082P06AtanPositive.lo = N3.frac (4688892815044413743731168588896131058290193474213216260965283370897848211574393970659676308993509244650517215723035780773262669424291114700729407995848909152864097082863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_207a87ad50b4d7ed
  have hBridge46 : q11EdgeS000G037082P06AtanPositive.hi = N3.frac (4688892815047212075333636088735795027159233929271671691894091616836127428920652823782651385615038526547873998444674403749274904126604852955898571461564502316322733351441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e3d1e79d703909f
  have hInt47 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (4688892815044413743731168588896131058290193474213216260965283370897848211574393970659676308993509244650517215723035780773262669424291114700729407995848909152864097082863 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4688892815044413743731168588896131058290193474213216260965283370897848211574393970659676308993509244650517215723035780773262669424291114700729407995848909152864097082863 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082P06AtanShifted.hi) = q11EdgeS000G037082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (4688892815047212075333636088735795027159233929271671691894091616836127428920652823782651385615038526547873998444674403749274904126604852955898571461564502316322733351441 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4688892815047212075333636088735795027159233929271671691894091616836127428920652823782651385615038526547873998444674403749274904126604852955898571461564502316322733351441 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082P06AtanShifted.lo) = q11EdgeS000G037082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G037082P06AtanValue_exact : atanI q11EdgeS000G037082P06AtanArgument = q11EdgeS000G037082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G037082P06AtanArgument q11EdgeS000G037082P06AtanMagnitude q11EdgeS000G037082P06AtanPositive q11EdgeS000G037082P06AtanValue
    q11EdgeS000G037082P06AtanMagnitude_exact q11EdgeS000G037082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P06AtanArgument = N3.frac (1756809949656135136881) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (0 : Int) * 82354336825000000000 ≤ (1756809949656135136881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1756809949656135136881 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G037082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082P06AtanPositive.lo = N3.frac (4688892815044413743731168588896131058290193474213216260965283370897848211574393970659676308993509244650517215723035780773262669424291114700729407995848909152864097082863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_207a87ad50b4d7ed
  have hBridge10 : q11EdgeS000G037082P06AtanPositive.hi = N3.frac (4688892815047212075333636088735795027159233929271671691894091616836127428920652823782651385615038526547873998444674403749274904126604852955898571461564502316322733351441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e3d1e79d703909f
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1675604500646 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) ≤ (4688892815044413743731168588896131058290193474213216260965283370897848211574393970659676308993509244650517215723035780773262669424291114700729407995848909152864097082863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1513965717866115865771922201310233996271172636820989240809173044182136220565438909412731558325771075114758349129744120297650133381249545850488790841948596087190284402688 rfl
  have hInt13 : (4688892815044413743731168588896131058290193474213216260965283370897848211574393970659676308993509244650517215723035780773262669424291114700729407995848909152864097082863 : Int) * 1099511627776 < ((1675604500646 : Int)+1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1562829653325326077477780028373910714674645692589606325477612055224630165215322085777842136853606611660367074183514247228103391448256988147390806623651403912809715597311 rfl
  have hBridge14 : (rdn q11EdgeS000G037082P06AtanPositive.lo) = N3.frac (1675604500646) 1099511627776 := root129_rdn_cert (1675604500646 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1675604500648 : Int)-1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) < (4688892815047212075333636088735795027159233929271671691894091616836127428920652823782651385615038526547873998444674403749274904126604852955898571461564502316322733351441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1513968481960737209368169391681349797843458400291883737891110637551736455877905514238141288557519310442866772202851331604229750940391980281790601196131001796497785225215 rfl
  have hInt17 : (4688892815047212075333636088735795027159233929271671691894091616836127428920652823782651385615038526547873998444674403749274904126604852955898571461564502316322733351441 : Int) * 1099511627776 ≤ (1675604500648 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1562826889230704733881532838002794913102359929118711828395674461855029929902855480952432406621858376332258651110407035921523773889114553716088996269468998203502214774784 rfl
  have hBridge18 : (rup q11EdgeS000G037082P06AtanPositive.hi) = N3.frac (1675604500648) 1099511627776 := root129_rup_cert (1675604500648 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G037082P06AtanValue.lo = N3.frac (837802250323) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G037082P06AtanValue.hi = N3.frac (209450562581) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1675604500646 : Int) * 549755813888 = (837802250323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G037082P06AtanPositive.lo) = q11EdgeS000G037082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1675604500648 : Int) * 137438953472 = (209450562581 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G037082P06AtanPositive.hi) = q11EdgeS000G037082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G037082P06 : EV := ⟨⟨((-907788443581 : Rat) / 1099511627776), ((-907788443579 : Rat) / 1099511627776)⟩, ⟨((749045023991 : Rat) / 2199023255552), ((749045023993 : Rat) / 2199023255552)⟩, ⟨((837802250323 : Rat) / 549755813888), ((209450562581 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G037082P06AtU_exact : edge q11EdgeS000G037082P06U q11EdgeS000G037082Y = q11EdgeS000G037082P06 := by
  refine q11Edge082_exact q11EdgeS000G037082P06U q11EdgeS000G037082Y q11EdgeS000G037082P06LogArgument q11EdgeS000G037082P06AtanArgument q11EdgeS000G037082P06LogValue q11EdgeS000G037082P06AtanValue q11EdgeS000G037082P06
    q11EdgeS000G037082P06LogArgument_exact q11EdgeS000G037082P06AtanArgument_exact q11EdgeS000G037082P06LogValue_exact q11EdgeS000G037082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P06U = N3.frac (1756809949656135136881) (1251034646447456845000) := rfl
  have hBridge5 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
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
  have hInt17 : 0 < (1251034646447456845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251034646447456844999 rfl
  have hInt18 : (0 : Int) * 1251034646447456845000 ≤ (1756809949656135136881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1756809949656135136881 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G037082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250206929289491369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250206929289491368 rfl
  have hInt22 : (0 : Int) * 250206929289491369 ≤ (16470867365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16470867365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G037082P06LogValue.lo = N3.frac (749045023991) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G037082P06LogValue.hi = N3.frac (749045023993) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749045023991 : Int) * (2199023255552 : Int) = (749045023991 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P06LogValue.lo) = N3.frac (749045023991) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749045023993 : Int) * (2199023255552 : Int) = (749045023993 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P06LogValue.hi) = N3.frac (749045023993) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G037082P06AtanValue.lo = N3.frac (837802250323) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G037082P06AtanValue.hi = N3.frac (209450562581) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749045023991 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449978231561 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449978231561) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (67098884903395899087876259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1756809949656135136881 : Int) * (-1449978231561 : Int) * (67098884903395899087876259840000 : Int) = (-62130150829052982093384074373201 : Int) * 1251034646447456845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P06LogValue.lo) - (1 : Rat))) = N3.frac (-62130150829052982093384074373201) (67098884903395899087876259840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149261157061899892658536448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16470867365000000 : Int) * (837802250323 : Int) * (2149261157061899892658536448 : Int) = (215614527237010334513984375 : Int) * 250206929289491369 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G037082Y * q11EdgeS000G037082P06AtanValue.lo) = N3.frac (215614527237010334513984375) (2149261157061899892658536448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (67098884903395899087876259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149261157061899892658536448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (211619560079940912507917434880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-62130150829052982093384074373201 : Int) * 2149261157061899892658536448 + (215614527237010334513984375 : Int) * 67098884903395899087876259840000) * (211619560079940912507917434880000 : Int) = (-174719199163676849050065157638557 : Int) * 67098884903395899087876259840000 * 2149261157061899892658536448 := rfl
  have hBridge57 : ((q11EdgeS000G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P06AtanValue.lo)) = N3.frac (-174719199163676849050065157638557) (211619560079940912507917434880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749045023993 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449978231559 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449978231559) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (211619560079940912507917434880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1756809949656135136881 : Int) * (-1449978231559 : Int) * (211619560079940912507917434880000 : Int) = (-195948937229819895840725752232883 : Int) * 1251034646447456845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P06LogValue.hi) - (1 : Rat))) = N3.frac (-195948937229819895840725752232883) (211619560079940912507917434880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (41331945328113459474202624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16470867365000000 : Int) * (209450562581 : Int) * (41331945328113459474202624 : Int) = (4146433216101301765703125 : Int) * 250206929289491369 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G037082Y * q11EdgeS000G037082P06AtanValue.hi) = N3.frac (4146433216101301765703125) (41331945328113459474202624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (211619560079940912507917434880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (41331945328113459474202624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (211619560079940912507917434880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-195948937229819895840725752232883 : Int) * 41331945328113459474202624 + (4146433216101301765703125 : Int) * 211619560079940912507917434880000) * (211619560079940912507917434880000 : Int) = (-174719199163381230800325752232883 : Int) * 211619560079940912507917434880000 * 41331945328113459474202624 := rfl
  have hBridge77 : ((q11EdgeS000G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P06AtanValue.hi)) = N3.frac (-174719199163381230800325752232883) (211619560079940912507917434880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (211619560079940912507917434880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-907788443581 : Int) * 211619560079940912507917434880000 ≤ (-174719199163676849050065157638557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92010751723482755337274175520768 rfl
  have hInt80 : (-174719199163676849050065157638557 : Int) * 1099511627776 < ((-907788443581 : Int)+1) * 211619560079940912507917434880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119608808356458157170643259359231 rfl
  have hBridge81 : (rdn ((q11EdgeS000G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P06AtanValue.lo))) = N3.frac (-907788443581) 1099511627776 := root129_rdn_cert (-907788443581 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (211619560079940912507917434880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-907788443579 : Int)-1) * 211619560079940912507917434880000 < (-174719199163381230800325752232883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205426894614807568232350107041791 rfl
  have hInt84 : (-174719199163381230800325752232883 : Int) * 1099511627776 ≤ (-907788443579 : Int) * 211619560079940912507917434880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6192665465133344275567327838208 rfl
  have hBridge85 : (rup ((q11EdgeS000G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P06AtanValue.hi))) = N3.frac (-907788443579) 1099511627776 := root129_rup_cert (-907788443579 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G037082P06.g.lo = N3.frac (-907788443581) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-907788443581 : Int) * 1099511627776 = (-907788443581 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P06AtanValue.lo))) = q11EdgeS000G037082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G037082P06.g.hi = N3.frac (-907788443579) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-907788443579 : Int) * 1099511627776 = (-907788443579 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P06AtanValue.hi))) = q11EdgeS000G037082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G037082P06.l.lo = N3.frac (749045023991) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749045023991 : Int) * 2199023255552 = (749045023991 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P06LogValue.lo) = q11EdgeS000G037082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G037082P06.l.hi = N3.frac (749045023993) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749045023993 : Int) * 2199023255552 = (749045023993 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P06LogValue.hi) = q11EdgeS000G037082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G037082P06.a.lo = N3.frac (837802250323) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (837802250323 : Int) * 549755813888 = (837802250323 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G037082P06AtanValue.lo = q11EdgeS000G037082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G037082P06.a.hi = N3.frac (209450562581) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (209450562581 : Int) * 137438953472 = (209450562581 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G037082P06AtanValue.hi = q11EdgeS000G037082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G037082P06_exact : edge (q11EdgeS000G037082X - pinnedEdge 6) q11EdgeS000G037082Y = q11EdgeS000G037082P06 := by
  rw [q11EdgeS000G037082P06U_exact]
  exact q11EdgeS000G037082P06AtU_exact

end Li2Lean.P0.Q11Data
end
