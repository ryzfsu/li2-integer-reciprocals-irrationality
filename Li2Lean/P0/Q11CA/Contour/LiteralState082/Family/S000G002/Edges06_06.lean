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
def q11EdgeS000G002082P06U : Rat := ((1757994713793116334129 : Rat) / 1250004595902350605000)
def q11EdgeS000G002082P06LogArgument : Rat := ((3090575540438937023615105439416223570188641 : Rat) / 1562511489776998830916296564343866025000000)
def q11EdgeS000G002082P06AtanArgument : Rat := ((1757994713793116334129 : Rat) / 5488780775000000000)
theorem q11EdgeS000G002082P06U_exact : q11EdgeS000G002082X - pinnedEdge 6 = q11EdgeS000G002082P06U := by
  have hBridge1 : q11EdgeS000G002082X = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999309695466939129 : Int) * 32 - (32 : Int) * 1250004595902350605000) * (1250004595902350605000 : Int) = (1757994713793116334129 : Int) * 1250004595902350605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G002082X - pinnedEdge 6) = N3.frac (1757994713793116334129) (1250004595902350605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G002082P06U = N3.frac (1757994713793116334129) (1250004595902350605000) := rfl
  have hInt9 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1757994713793116334129 : Int) * 1250004595902350605000 = (1757994713793116334129 : Int) * 1250004595902350605000 := rfl
  have hBridge12 : (q11EdgeS000G002082X - pinnedEdge 6) = q11EdgeS000G002082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G002082P06LogArgument_exact : q11EdgeS000G002082P06U ^ 2 + q11EdgeS000G002082Y ^ 2 = q11EdgeS000G002082P06LogArgument := by
  have hBridge1 : q11EdgeS000G002082P06U = N3.frac (1757994713793116334129) (1250004595902350605000) := rfl
  have hInt2 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1757994713793116334129 : Int) * (1757994713793116334129 : Int) * (1562511489776998830916296564343866025000000 : Int) = (3090545413724541014014480439416223570188641 : Int) * 1250004595902350605000 * 1250004595902350605000 := rfl
  have hBridge6 : (q11EdgeS000G002082P06U * q11EdgeS000G002082P06U) = N3.frac (3090545413724541014014480439416223570188641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P06U ^ 2) = (q11EdgeS000G002082P06U * q11EdgeS000G002082P06U) := pow_two q11EdgeS000G002082P06U
  have hBridge8 : (q11EdgeS000G002082P06U ^ 2) = N3.frac (3090545413724541014014480439416223570188641) (1562511489776998830916296564343866025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt10 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1097756155000000 : Int) * (1097756155000000 : Int) * (62500459591079953236651862573754641 : Int) = (1205068575840384025000000000000 : Int) * 250000919180470121 * 250000919180470121 := rfl
  have hBridge14 : (q11EdgeS000G002082Y * q11EdgeS000G002082Y) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G002082Y ^ 2) = (q11EdgeS000G002082Y * q11EdgeS000G002082Y) := pow_two q11EdgeS000G002082Y
  have hBridge16 : (q11EdgeS000G002082Y ^ 2) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := hBridge15.trans hBridge14
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3090545413724541014014480439416223570188641 : Int) * 62500459591079953236651862573754641 + (1205068575840384025000000000000 : Int) * 1562511489776998830916296564343866025000000) * (1562511489776998830916296564343866025000000 : Int) = (3090575540438937023615105439416223570188641 : Int) * 1562511489776998830916296564343866025000000 * 62500459591079953236651862573754641 := rfl
  have hBridge21 : ((q11EdgeS000G002082P06U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = N3.frac (3090575540438937023615105439416223570188641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G002082P06LogArgument = N3.frac (3090575540438937023615105439416223570188641) (1562511489776998830916296564343866025000000) := rfl
  have hInt23 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3090575540438937023615105439416223570188641 : Int) * 1562511489776998830916296564343866025000000 = (3090575540438937023615105439416223570188641 : Int) * 1562511489776998830916296564343866025000000 := rfl
  have hBridge26 : ((q11EdgeS000G002082P06U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = q11EdgeS000G002082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G002082P06AtanArgument_exact : q11EdgeS000G002082P06U / q11EdgeS000G002082Y = q11EdgeS000G002082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G002082P06U = N3.frac (1757994713793116334129) (1250004595902350605000) := rfl
  have hBridge2 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097756155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1757994713793116334129 : Int) * 250000919180470121 * (5488780775000000000 : Int) = (1757994713793116334129 : Int) * 1250004595902350605000 * (1097756155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G002082P06U / q11EdgeS000G002082Y) = N3.frac (1757994713793116334129) (5488780775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G002082P06AtanArgument = N3.frac (1757994713793116334129) (5488780775000000000) := rfl
  have hInt10 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1757994713793116334129 : Int) * 5488780775000000000 = (1757994713793116334129 : Int) * 5488780775000000000 := rfl
  have hBridge13 : (q11EdgeS000G002082P06U / q11EdgeS000G002082Y) = q11EdgeS000G002082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G002082P06LogK : Int := 1
def q11EdgeS000G002082P06LogDown : Rat := ((543695800873 : Rat) / 549755813888)
def q11EdgeS000G002082P06LogUp : Rat := ((1087391601747 : Rat) / 1099511627776)
def q11EdgeS000G002082P06LogY : Rat := ((-6060013015 : Rat) / 1093451614761)
theorem q11EdgeS000G002082P06LogK_exact : logRed q11EdgeS000G002082P06LogArgument = q11EdgeS000G002082P06LogK := by
  have hBridge1 : q11EdgeS000G002082P06LogArgument = N3.frac (3090575540438937023615105439416223570188641) (1562511489776998830916296564343866025000000) := rfl
  have hInt2 : (1562511489776998830916296564343866025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (281125787500442361932923267486811057076961 : Int) * 3090575540438937023615105439416223570188641 + (-556053819968710803735016515987456591632433 : Int) * 1562511489776998830916296564343866025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G002082P06LogArgument.num = (3090575540438937023615105439416223570188641 : Int) ∧ q11EdgeS000G002082P06LogArgument.den = (1562511489776998830916296564343866025000000 : Nat) := N3.canonical hInt2 (281125787500442361932923267486811057076961) (-556053819968710803735016515987456591632433) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3090575540438937023615105439416223570188641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3090575540438937023615105439416223570188641 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3090575540438937023615105439416223570188641 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562511489776998830916296564343866025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562511489776998830916296564343866025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562511489776998830916296564343866025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3125022979553997661832593128687732050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3090575540438937023615105439416223570188641 : Int) * 1 * (3125022979553997661832593128687732050000000 : Int) = (3090575540438937023615105439416223570188641 : Int) * 1562511489776998830916296564343866025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G002082P06LogArgument / pow2z (1 : Int)) = N3.frac (3090575540438937023615105439416223570188641) (3125022979553997661832593128687732050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3125022979553997661832593128687732050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125022979553997661832593128687732049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3090575540438937023615105439416223570188641 : Int) * 3 ≤ (4 : Int) * 3125022979553997661832593128687732050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3228365296899179576485056196502257489434077 rfl
  have hBridge42 : (q11EdgeS000G002082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3125022979553997661832593128687732050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125022979553997661832593128687732049999999 rfl
  have hInt45 : (2 : Int) * 3125022979553997661832593128687732050000000 ≤ (3090575540438937023615105439416223570188641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3021680662208815747180130060873206610565923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G002082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G002082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G002082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3090575540438937023615105439416223570188641 : Int) - (Nat.log2 1562511489776998830916296564343866025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G002082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G002082P06LogDown_exact : rdn (q11EdgeS000G002082P06LogArgument / pow2z q11EdgeS000G002082P06LogK) = q11EdgeS000G002082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G002082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G002082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P06LogArgument = N3.frac (3090575540438937023615105439416223570188641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125022979553997661832593128687732050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3090575540438937023615105439416223570188641 : Int) * 1 * (3125022979553997661832593128687732050000000 : Int) = (3090575540438937023615105439416223570188641 : Int) * 1562511489776998830916296564343866025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P06LogArgument / pow2z q11EdgeS000G002082P06LogK) = N3.frac (3090575540438937023615105439416223570188641) (3125022979553997661832593128687732050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125022979553997661832593128687732050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087391601746 : Int) * 3125022979553997661832593128687732050000000 ≤ (3090575540438937023615105439416223570188641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2427634168514841881937271931290693995292416 rfl
  have hInt18 : (3090575540438937023615105439416223570188641 : Int) * 1099511627776 < ((1087391601746 : Int)+1) * 3125022979553997661832593128687732050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697388811039155779895321197397038054707583 rfl
  have hBridge19 : (rdn (q11EdgeS000G002082P06LogArgument / pow2z q11EdgeS000G002082P06LogK)) = N3.frac (1087391601746) 1099511627776 := root129_rdn_cert (1087391601746 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082P06LogDown = N3.frac (543695800873) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087391601746 : Int) * 549755813888 = (543695800873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G002082P06LogArgument / pow2z q11EdgeS000G002082P06LogK)) = q11EdgeS000G002082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082P06LogUp_exact : rup (q11EdgeS000G002082P06LogArgument / pow2z q11EdgeS000G002082P06LogK) = q11EdgeS000G002082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G002082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G002082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P06LogArgument = N3.frac (3090575540438937023615105439416223570188641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125022979553997661832593128687732050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3090575540438937023615105439416223570188641 : Int) * 1 * (3125022979553997661832593128687732050000000 : Int) = (3090575540438937023615105439416223570188641 : Int) * 1562511489776998830916296564343866025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P06LogArgument / pow2z q11EdgeS000G002082P06LogK) = N3.frac (3090575540438937023615105439416223570188641) (3125022979553997661832593128687732050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125022979553997661832593128687732050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087391601747 : Int)-1) * 3125022979553997661832593128687732050000000 < (3090575540438937023615105439416223570188641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2427634168514841881937271931290693995292415 rfl
  have hInt18 : (3090575540438937023615105439416223570188641 : Int) * 1099511627776 ≤ (1087391601747 : Int) * 3125022979553997661832593128687732050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 697388811039155779895321197397038054707584 rfl
  have hBridge19 : (rup (q11EdgeS000G002082P06LogArgument / pow2z q11EdgeS000G002082P06LogK)) = N3.frac (1087391601747) 1099511627776 := root129_rup_cert (1087391601747 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082P06LogUp = N3.frac (1087391601747) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087391601747 : Int) * 1099511627776 = (1087391601747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G002082P06LogArgument / pow2z q11EdgeS000G002082P06LogK)) = q11EdgeS000G002082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082P06LogY_exact : logCoordinate q11EdgeS000G002082P06LogDown = q11EdgeS000G002082P06LogY := by
  have hBridge1 : q11EdgeS000G002082P06LogDown = N3.frac (543695800873) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((543695800873 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-6060013015 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G002082P06LogDown - (1 : Rat)) = N3.frac (-6060013015) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((543695800873 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1093451614761 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G002082P06LogDown + (1 : Rat)) = N3.frac (1093451614761) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6060013015 : Int) * 549755813888 * (1093451614761 : Int) = (-6060013015 : Int) * 549755813888 * (1093451614761 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G002082P06LogDown - (1 : Rat)) / (q11EdgeS000G002082P06LogDown + (1 : Rat))) = N3.frac (-6060013015) (1093451614761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G002082P06LogDown = ((q11EdgeS000G002082P06LogDown - (1 : Rat)) / (q11EdgeS000G002082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G002082P06LogDown = N3.frac (-6060013015) (1093451614761) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G002082P06LogY = N3.frac (-6060013015) (1093451614761) := rfl
  have hInt23 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6060013015 : Int) * 1093451614761 = (-6060013015 : Int) * 1093451614761 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G002082P06LogDown = q11EdgeS000G002082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G002082P06LogH0 : Rat := ((331824016172222844594710631436325786987822711660912122312033372901564933688296671451259595657020948261602534740564397956 : Rat) / 331820618839430256174976417673240390596281734207023795490733284207209886899609015251782809009326528274855976655310645131)
def q11EdgeS000G002082P06LogH1 : Rat := ((92510489162328040157349807331211834982378684080389309103758741207275557851566589009753947175657 : Rat) / 277526352871604417919328560578998135391965727832241149662777903536494913255084704126053524190811)
def q11EdgeS000G002082P06LogH2 : Rat := ((232121097902487801898081674417525809947007172633487982215338787561594016 : Rat) / 1160580026756641986451032394435272984387889336386466589330418296980234455)
def q11EdgeS000G002082P06LogH3 : Rat := ((194140579873679137961623184115097315122900893671 : Rat) / 1358951593891657463930911218609980788856151077597)
def q11EdgeS000G002082P06LogH4 : Rat := ((162374460319475303808276 : Rat) / 1461333419117535764884259)
def q11EdgeS000G002082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082P06LogP1 : Rat := ((36723757741969390225 : Rat) / 1195636433823438353087121)
def q11EdgeS000G002082P06LogP2 : Rat := ((1348634382690856726640726680858325550625 : Rat) / 1429546481886029280239010502693616154511016068641)
def q11EdgeS000G002082P06LogP3 : Rat := ((49526922352429459112573733079717186995383686536768617640625 : Rat) / 1709217857587054561864247708168311122462164295405523522468434219189072561)
def q11EdgeS000G002082P06LogP4 : Rat := ((1818814698175948193644601743285297967451703176557596069058979100855709437890625 : Rat) / 2043603143872723441042328491536258996977202177673775738425910016950553452151078275837303223586881)
def q11EdgeS000G002082P06LogP5 : Rat := ((66793710353346697245868999781861040057654777809601357592412237119451278482631412419609541494140625 : Rat) / 2443406375090350068197553621048406512572620042797175221340854183707636439897120930490400684523222617296666737189105659601)
def q11EdgeS000G002082P06LogP6 : Rat := ((2452916037703576788147780645357226511222673957431206858041632482975390386682860292619215163120420571327479941650390625 : Rat) / 2921425684694480729687999843950828103663022142440952188837499081443181270963224697231645357909224290368639940717994985407835759928478151323098721)
theorem q11EdgeS000G002082P06LogH6_exact : hsum (q11EdgeS000G002082P06LogY ^ 2) 6 0 = q11EdgeS000G002082P06LogH6 := by
  have hBridge1 : q11EdgeS000G002082P06LogY = N3.frac (-6060013015) (1093451614761) := rfl
  have hInt2 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6060013015 : Int) * (-6060013015 : Int) * (1195636433823438353087121 : Int) = (36723757741969390225 : Int) * 1093451614761 * 1093451614761 := rfl
  have hBridge6 : (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) = N3.frac (36723757741969390225) (1195636433823438353087121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P06LogY ^ 2) = (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) := pow_two q11EdgeS000G002082P06LogY
  have hBridge8 : (q11EdgeS000G002082P06LogY ^ 2) = N3.frac (36723757741969390225) (1195636433823438353087121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G002082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G002082P06LogH5_exact : hsum (q11EdgeS000G002082P06LogY ^ 2) 5 1 = q11EdgeS000G002082P06LogH5 := by
  have hBridge1 : q11EdgeS000G002082P06LogY = N3.frac (-6060013015) (1093451614761) := rfl
  have hInt2 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6060013015 : Int) * (-6060013015 : Int) * (1195636433823438353087121 : Int) = (36723757741969390225 : Int) * 1093451614761 * 1093451614761 := rfl
  have hBridge6 : (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) = N3.frac (36723757741969390225) (1195636433823438353087121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P06LogY ^ 2) = (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) := pow_two q11EdgeS000G002082P06LogY
  have hBridge8 : (q11EdgeS000G002082P06LogY ^ 2) = N3.frac (36723757741969390225) (1195636433823438353087121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36723757741969390225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1195636433823438353087121 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G002082P06LogY ^ 2) * q11EdgeS000G002082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082P06LogY ^ 2) * q11EdgeS000G002082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082P06LogY ^ 2) * q11EdgeS000G002082P06LogH6)) = q11EdgeS000G002082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P06LogY ^ 2) 5 0 q11EdgeS000G002082P06LogH6 q11EdgeS000G002082P06LogH5 q11EdgeS000G002082P06LogH6_exact hBridge32
theorem q11EdgeS000G002082P06LogH4_exact : hsum (q11EdgeS000G002082P06LogY ^ 2) 4 2 = q11EdgeS000G002082P06LogH4 := by
  have hBridge1 : q11EdgeS000G002082P06LogY = N3.frac (-6060013015) (1093451614761) := rfl
  have hInt2 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6060013015 : Int) * (-6060013015 : Int) * (1195636433823438353087121 : Int) = (36723757741969390225 : Int) * 1093451614761 * 1093451614761 := rfl
  have hBridge6 : (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) = N3.frac (36723757741969390225) (1195636433823438353087121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P06LogY ^ 2) = (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) := pow_two q11EdgeS000G002082P06LogY
  have hBridge8 : (q11EdgeS000G002082P06LogY ^ 2) = N3.frac (36723757741969390225) (1195636433823438353087121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P06LogH4 = N3.frac (162374460319475303808276) (1461333419117535764884259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13152000772057821883958331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36723757741969390225 : Int) * (1 : Int) * (13152000772057821883958331 : Int) = (36723757741969390225 : Int) * 1195636433823438353087121 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G002082P06LogY ^ 2) * q11EdgeS000G002082P06LogH5) = N3.frac (36723757741969390225) (13152000772057821883958331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13152000772057821883958331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1461333419117535764884259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13152000772057821883958331 + (36723757741969390225 : Int) * 9) * (1461333419117535764884259 : Int) = (162374460319475303808276 : Int) * 9 * 13152000772057821883958331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082P06LogY ^ 2) * q11EdgeS000G002082P06LogH5)) = N3.frac (162374460319475303808276) (1461333419117535764884259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1461333419117535764884259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1461333419117535764884259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (162374460319475303808276 : Int) * 1461333419117535764884259 = (162374460319475303808276 : Int) * 1461333419117535764884259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082P06LogY ^ 2) * q11EdgeS000G002082P06LogH5)) = q11EdgeS000G002082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P06LogY ^ 2) 4 1 q11EdgeS000G002082P06LogH5 q11EdgeS000G002082P06LogH4 q11EdgeS000G002082P06LogH5_exact hBridge32
theorem q11EdgeS000G002082P06LogH3_exact : hsum (q11EdgeS000G002082P06LogY ^ 2) 3 3 = q11EdgeS000G002082P06LogH3 := by
  have hBridge1 : q11EdgeS000G002082P06LogY = N3.frac (-6060013015) (1093451614761) := rfl
  have hInt2 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6060013015 : Int) * (-6060013015 : Int) * (1195636433823438353087121 : Int) = (36723757741969390225 : Int) * 1093451614761 * 1093451614761 := rfl
  have hBridge6 : (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) = N3.frac (36723757741969390225) (1195636433823438353087121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P06LogY ^ 2) = (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) := pow_two q11EdgeS000G002082P06LogY
  have hBridge8 : (q11EdgeS000G002082P06LogY ^ 2) = N3.frac (36723757741969390225) (1195636433823438353087121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P06LogH3 = N3.frac (194140579873679137961623184115097315122900893671) (1358951593891657463930911218609980788856151077597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P06LogH4 = N3.frac (162374460319475303808276) (1461333419117535764884259) := rfl
  have hInt19 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1461333419117535764884259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194135941984522494847273031229997255550878725371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36723757741969390225 : Int) * (162374460319475303808276 : Int) * (194135941984522494847273031229997255550878725371 : Int) = (662555593806159192878983585722796003166900 : Int) * 1195636433823438353087121 * 1461333419117535764884259 := rfl
  have hBridge23 : ((q11EdgeS000G002082P06LogY ^ 2) * q11EdgeS000G002082P06LogH4) = N3.frac (662555593806159192878983585722796003166900) (194135941984522494847273031229997255550878725371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (194135941984522494847273031229997255550878725371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1358951593891657463930911218609980788856151077597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 194135941984522494847273031229997255550878725371 + (662555593806159192878983585722796003166900 : Int) * 7) * (1358951593891657463930911218609980788856151077597 : Int) = (194140579873679137961623184115097315122900893671 : Int) * 7 * 194135941984522494847273031229997255550878725371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082P06LogY ^ 2) * q11EdgeS000G002082P06LogH4)) = N3.frac (194140579873679137961623184115097315122900893671) (1358951593891657463930911218609980788856151077597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1358951593891657463930911218609980788856151077597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1358951593891657463930911218609980788856151077597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (194140579873679137961623184115097315122900893671 : Int) * 1358951593891657463930911218609980788856151077597 = (194140579873679137961623184115097315122900893671 : Int) * 1358951593891657463930911218609980788856151077597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082P06LogY ^ 2) * q11EdgeS000G002082P06LogH4)) = q11EdgeS000G002082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P06LogY ^ 2) 3 2 q11EdgeS000G002082P06LogH4 q11EdgeS000G002082P06LogH3 q11EdgeS000G002082P06LogH4_exact hBridge32
theorem q11EdgeS000G002082P06LogH2_exact : hsum (q11EdgeS000G002082P06LogY ^ 2) 2 4 = q11EdgeS000G002082P06LogH2 := by
  have hBridge1 : q11EdgeS000G002082P06LogY = N3.frac (-6060013015) (1093451614761) := rfl
  have hInt2 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6060013015 : Int) * (-6060013015 : Int) * (1195636433823438353087121 : Int) = (36723757741969390225 : Int) * 1093451614761 * 1093451614761 := rfl
  have hBridge6 : (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) = N3.frac (36723757741969390225) (1195636433823438353087121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P06LogY ^ 2) = (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) := pow_two q11EdgeS000G002082P06LogY
  have hBridge8 : (q11EdgeS000G002082P06LogY ^ 2) = N3.frac (36723757741969390225) (1195636433823438353087121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P06LogH2 = N3.frac (232121097902487801898081674417525809947007172633487982215338787561594016) (1160580026756641986451032394435272984387889336386466589330418296980234455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P06LogH3 = N3.frac (194140579873679137961623184115097315122900893671) (1358951593891657463930911218609980788856151077597) := rfl
  have hInt19 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1358951593891657463930911218609980788856151077597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232116005351328397290206478887054596877577867277293317866083659396046891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36723757741969390225 : Int) * (194140579873679137961623184115097315122900893671 : Int) * (232116005351328397290206478887054596877577867277293317866083659396046891 : Int) = (1018510231880921575039106094242613885861071238932869851025633109425 : Int) * 1195636433823438353087121 * 1358951593891657463930911218609980788856151077597 := rfl
  have hBridge23 : ((q11EdgeS000G002082P06LogY ^ 2) * q11EdgeS000G002082P06LogH3) = N3.frac (1018510231880921575039106094242613885861071238932869851025633109425) (232116005351328397290206478887054596877577867277293317866083659396046891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232116005351328397290206478887054596877577867277293317866083659396046891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1160580026756641986451032394435272984387889336386466589330418296980234455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 232116005351328397290206478887054596877577867277293317866083659396046891 + (1018510231880921575039106094242613885861071238932869851025633109425 : Int) * 5) * (1160580026756641986451032394435272984387889336386466589330418296980234455 : Int) = (232121097902487801898081674417525809947007172633487982215338787561594016 : Int) * 5 * 232116005351328397290206478887054596877577867277293317866083659396046891 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082P06LogY ^ 2) * q11EdgeS000G002082P06LogH3)) = N3.frac (232121097902487801898081674417525809947007172633487982215338787561594016) (1160580026756641986451032394435272984387889336386466589330418296980234455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1160580026756641986451032394435272984387889336386466589330418296980234455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1160580026756641986451032394435272984387889336386466589330418296980234455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (232121097902487801898081674417525809947007172633487982215338787561594016 : Int) * 1160580026756641986451032394435272984387889336386466589330418296980234455 = (232121097902487801898081674417525809947007172633487982215338787561594016 : Int) * 1160580026756641986451032394435272984387889336386466589330418296980234455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082P06LogY ^ 2) * q11EdgeS000G002082P06LogH3)) = q11EdgeS000G002082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P06LogY ^ 2) 2 3 q11EdgeS000G002082P06LogH3 q11EdgeS000G002082P06LogH2 q11EdgeS000G002082P06LogH3_exact hBridge32
theorem q11EdgeS000G002082P06LogH1_exact : hsum (q11EdgeS000G002082P06LogY ^ 2) 1 5 = q11EdgeS000G002082P06LogH1 := by
  have hBridge1 : q11EdgeS000G002082P06LogY = N3.frac (-6060013015) (1093451614761) := rfl
  have hInt2 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6060013015 : Int) * (-6060013015 : Int) * (1195636433823438353087121 : Int) = (36723757741969390225 : Int) * 1093451614761 * 1093451614761 := rfl
  have hBridge6 : (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) = N3.frac (36723757741969390225) (1195636433823438353087121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P06LogY ^ 2) = (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) := pow_two q11EdgeS000G002082P06LogY
  have hBridge8 : (q11EdgeS000G002082P06LogY ^ 2) = N3.frac (36723757741969390225) (1195636433823438353087121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P06LogH1 = N3.frac (92510489162328040157349807331211834982378684080389309103758741207275557851566589009753947175657) (277526352871604417919328560578998135391965727832241149662777903536494913255084704126053524190811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P06LogH2 = N3.frac (232121097902487801898081674417525809947007172633487982215338787561594016) (1160580026756641986451032394435272984387889336386466589330418296980234455) := rfl
  have hInt19 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1160580026756641986451032394435272984387889336386466589330418296980234455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (277526352871604417919328560578998135391965727832241149662777903536494913255084704126053524190811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36723757741969390225 : Int) * (232121097902487801898081674417525809947007172633487982215338787561594016 : Int) * (277526352871604417919328560578998135391965727832241149662777903536494913255084704126053524190811 : Int) = (1704871793234184240287138212456518390108136308925882832773361777253433205020967736105778720 : Int) * 1195636433823438353087121 * 1160580026756641986451032394435272984387889336386466589330418296980234455 := rfl
  have hBridge23 : ((q11EdgeS000G002082P06LogY ^ 2) * q11EdgeS000G002082P06LogH2) = N3.frac (1704871793234184240287138212456518390108136308925882832773361777253433205020967736105778720) (277526352871604417919328560578998135391965727832241149662777903536494913255084704126053524190811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (277526352871604417919328560578998135391965727832241149662777903536494913255084704126053524190811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (277526352871604417919328560578998135391965727832241149662777903536494913255084704126053524190811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 277526352871604417919328560578998135391965727832241149662777903536494913255084704126053524190811 + (1704871793234184240287138212456518390108136308925882832773361777253433205020967736105778720 : Int) * 3) * (277526352871604417919328560578998135391965727832241149662777903536494913255084704126053524190811 : Int) = (92510489162328040157349807331211834982378684080389309103758741207275557851566589009753947175657 : Int) * 3 * 277526352871604417919328560578998135391965727832241149662777903536494913255084704126053524190811 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082P06LogY ^ 2) * q11EdgeS000G002082P06LogH2)) = N3.frac (92510489162328040157349807331211834982378684080389309103758741207275557851566589009753947175657) (277526352871604417919328560578998135391965727832241149662777903536494913255084704126053524190811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (277526352871604417919328560578998135391965727832241149662777903536494913255084704126053524190811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (277526352871604417919328560578998135391965727832241149662777903536494913255084704126053524190811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (92510489162328040157349807331211834982378684080389309103758741207275557851566589009753947175657 : Int) * 277526352871604417919328560578998135391965727832241149662777903536494913255084704126053524190811 = (92510489162328040157349807331211834982378684080389309103758741207275557851566589009753947175657 : Int) * 277526352871604417919328560578998135391965727832241149662777903536494913255084704126053524190811 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082P06LogY ^ 2) * q11EdgeS000G002082P06LogH2)) = q11EdgeS000G002082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P06LogY ^ 2) 1 4 q11EdgeS000G002082P06LogH2 q11EdgeS000G002082P06LogH1 q11EdgeS000G002082P06LogH2_exact hBridge32
theorem q11EdgeS000G002082P06LogH0_exact : hsum (q11EdgeS000G002082P06LogY ^ 2) 0 6 = q11EdgeS000G002082P06LogH0 := by
  have hBridge1 : q11EdgeS000G002082P06LogY = N3.frac (-6060013015) (1093451614761) := rfl
  have hInt2 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6060013015 : Int) * (-6060013015 : Int) * (1195636433823438353087121 : Int) = (36723757741969390225 : Int) * 1093451614761 * 1093451614761 := rfl
  have hBridge6 : (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) = N3.frac (36723757741969390225) (1195636433823438353087121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P06LogY ^ 2) = (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) := pow_two q11EdgeS000G002082P06LogY
  have hBridge8 : (q11EdgeS000G002082P06LogY ^ 2) = N3.frac (36723757741969390225) (1195636433823438353087121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P06LogH0 = N3.frac (331824016172222844594710631436325786987822711660912122312033372901564933688296671451259595657020948261602534740564397956) (331820618839430256174976417673240390596281734207023795490733284207209886899609015251782809009326528274855976655310645131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P06LogH1 = N3.frac (92510489162328040157349807331211834982378684080389309103758741207275557851566589009753947175657) (277526352871604417919328560578998135391965727832241149662777903536494913255084704126053524190811) := rfl
  have hInt19 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (277526352871604417919328560578998135391965727832241149662777903536494913255084704126053524190811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (331820618839430256174976417673240390596281734207023795490733284207209886899609015251782809009326528274855976655310645131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36723757741969390225 : Int) * (92510489162328040157349807331211834982378684080389309103758741207275557851566589009753947175657 : Int) * (331820618839430256174976417673240390596281734207023795490733284207209886899609015251782809009326528274855976655310645131 : Int) = (3397332792588419734213763085396391540977453888326821300088694355046788687656199476786647694419986746558085253752825 : Int) * 1195636433823438353087121 * 277526352871604417919328560578998135391965727832241149662777903536494913255084704126053524190811 := rfl
  have hBridge23 : ((q11EdgeS000G002082P06LogY ^ 2) * q11EdgeS000G002082P06LogH1) = N3.frac (3397332792588419734213763085396391540977453888326821300088694355046788687656199476786647694419986746558085253752825) (331820618839430256174976417673240390596281734207023795490733284207209886899609015251782809009326528274855976655310645131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (331820618839430256174976417673240390596281734207023795490733284207209886899609015251782809009326528274855976655310645131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (331820618839430256174976417673240390596281734207023795490733284207209886899609015251782809009326528274855976655310645131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 331820618839430256174976417673240390596281734207023795490733284207209886899609015251782809009326528274855976655310645131 + (3397332792588419734213763085396391540977453888326821300088694355046788687656199476786647694419986746558085253752825 : Int) * 1) * (331820618839430256174976417673240390596281734207023795490733284207209886899609015251782809009326528274855976655310645131 : Int) = (331824016172222844594710631436325786987822711660912122312033372901564933688296671451259595657020948261602534740564397956 : Int) * 1 * 331820618839430256174976417673240390596281734207023795490733284207209886899609015251782809009326528274855976655310645131 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082P06LogY ^ 2) * q11EdgeS000G002082P06LogH1)) = N3.frac (331824016172222844594710631436325786987822711660912122312033372901564933688296671451259595657020948261602534740564397956) (331820618839430256174976417673240390596281734207023795490733284207209886899609015251782809009326528274855976655310645131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (331820618839430256174976417673240390596281734207023795490733284207209886899609015251782809009326528274855976655310645131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (331820618839430256174976417673240390596281734207023795490733284207209886899609015251782809009326528274855976655310645131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (331824016172222844594710631436325786987822711660912122312033372901564933688296671451259595657020948261602534740564397956 : Int) * 331820618839430256174976417673240390596281734207023795490733284207209886899609015251782809009326528274855976655310645131 = (331824016172222844594710631436325786987822711660912122312033372901564933688296671451259595657020948261602534740564397956 : Int) * 331820618839430256174976417673240390596281734207023795490733284207209886899609015251782809009326528274855976655310645131 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082P06LogY ^ 2) * q11EdgeS000G002082P06LogH1)) = q11EdgeS000G002082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P06LogY ^ 2) 0 5 q11EdgeS000G002082P06LogH1 q11EdgeS000G002082P06LogH0 q11EdgeS000G002082P06LogH1_exact hBridge32
theorem q11EdgeS000G002082P06LogP0_exact : (q11EdgeS000G002082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G002082P06LogP0 := by
  have hBridge1 : q11EdgeS000G002082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G002082P06LogP1_exact : (q11EdgeS000G002082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G002082P06LogP1 := by
  have hBridge1 : q11EdgeS000G002082P06LogP1 = N3.frac (36723757741969390225) (1195636433823438353087121) := rfl
  have hBridge2 : q11EdgeS000G002082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082P06LogY = N3.frac (-6060013015) (1093451614761) := rfl
  have hInt4 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6060013015 : Int) * (-6060013015 : Int) * (1195636433823438353087121 : Int) = (36723757741969390225 : Int) * 1093451614761 * 1093451614761 := rfl
  have hBridge8 : (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) = N3.frac (36723757741969390225) (1195636433823438353087121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P06LogY ^ 2) = (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) := pow_two q11EdgeS000G002082P06LogY
  have hBridge10 : (q11EdgeS000G002082P06LogY ^ 2) = N3.frac (36723757741969390225) (1195636433823438353087121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (36723757741969390225 : Int) * (1195636433823438353087121 : Int) = (36723757741969390225 : Int) * 1 * 1195636433823438353087121 := rfl
  have hBridge15 : (q11EdgeS000G002082P06LogP0 * (q11EdgeS000G002082P06LogY ^ 2)) = N3.frac (36723757741969390225) (1195636433823438353087121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36723757741969390225 : Int) * 1195636433823438353087121 = (36723757741969390225 : Int) * 1195636433823438353087121 := rfl
  have hBridge19 : (q11EdgeS000G002082P06LogP0 * (q11EdgeS000G002082P06LogY ^ 2)) = q11EdgeS000G002082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P06LogY ^ 2) 0 q11EdgeS000G002082P06LogP0 q11EdgeS000G002082P06LogP1 q11EdgeS000G002082P06LogP0_exact hBridge19
theorem q11EdgeS000G002082P06LogP2_exact : (q11EdgeS000G002082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G002082P06LogP2 := by
  have hBridge1 : q11EdgeS000G002082P06LogP2 = N3.frac (1348634382690856726640726680858325550625) (1429546481886029280239010502693616154511016068641) := rfl
  have hBridge2 : q11EdgeS000G002082P06LogP1 = N3.frac (36723757741969390225) (1195636433823438353087121) := rfl
  have hBridge3 : q11EdgeS000G002082P06LogY = N3.frac (-6060013015) (1093451614761) := rfl
  have hInt4 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6060013015 : Int) * (-6060013015 : Int) * (1195636433823438353087121 : Int) = (36723757741969390225 : Int) * 1093451614761 * 1093451614761 := rfl
  have hBridge8 : (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) = N3.frac (36723757741969390225) (1195636433823438353087121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P06LogY ^ 2) = (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) := pow_two q11EdgeS000G002082P06LogY
  have hBridge10 : (q11EdgeS000G002082P06LogY ^ 2) = N3.frac (36723757741969390225) (1195636433823438353087121) := hBridge9.trans hBridge8
  have hInt11 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1429546481886029280239010502693616154511016068641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36723757741969390225 : Int) * (36723757741969390225 : Int) * (1429546481886029280239010502693616154511016068641 : Int) = (1348634382690856726640726680858325550625 : Int) * 1195636433823438353087121 * 1195636433823438353087121 := rfl
  have hBridge15 : (q11EdgeS000G002082P06LogP1 * (q11EdgeS000G002082P06LogY ^ 2)) = N3.frac (1348634382690856726640726680858325550625) (1429546481886029280239010502693616154511016068641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1429546481886029280239010502693616154511016068641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1429546481886029280239010502693616154511016068641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1348634382690856726640726680858325550625 : Int) * 1429546481886029280239010502693616154511016068641 = (1348634382690856726640726680858325550625 : Int) * 1429546481886029280239010502693616154511016068641 := rfl
  have hBridge19 : (q11EdgeS000G002082P06LogP1 * (q11EdgeS000G002082P06LogY ^ 2)) = q11EdgeS000G002082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P06LogY ^ 2) 1 q11EdgeS000G002082P06LogP1 q11EdgeS000G002082P06LogP2 q11EdgeS000G002082P06LogP1_exact hBridge19
theorem q11EdgeS000G002082P06LogP3_exact : (q11EdgeS000G002082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G002082P06LogP3 := by
  have hBridge1 : q11EdgeS000G002082P06LogP3 = N3.frac (49526922352429459112573733079717186995383686536768617640625) (1709217857587054561864247708168311122462164295405523522468434219189072561) := rfl
  have hBridge2 : q11EdgeS000G002082P06LogP2 = N3.frac (1348634382690856726640726680858325550625) (1429546481886029280239010502693616154511016068641) := rfl
  have hBridge3 : q11EdgeS000G002082P06LogY = N3.frac (-6060013015) (1093451614761) := rfl
  have hInt4 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6060013015 : Int) * (-6060013015 : Int) * (1195636433823438353087121 : Int) = (36723757741969390225 : Int) * 1093451614761 * 1093451614761 := rfl
  have hBridge8 : (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) = N3.frac (36723757741969390225) (1195636433823438353087121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P06LogY ^ 2) = (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) := pow_two q11EdgeS000G002082P06LogY
  have hBridge10 : (q11EdgeS000G002082P06LogY ^ 2) = N3.frac (36723757741969390225) (1195636433823438353087121) := hBridge9.trans hBridge8
  have hInt11 : (1429546481886029280239010502693616154511016068641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1709217857587054561864247708168311122462164295405523522468434219189072561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1348634382690856726640726680858325550625 : Int) * (36723757741969390225 : Int) * (1709217857587054561864247708168311122462164295405523522468434219189072561 : Int) = (49526922352429459112573733079717186995383686536768617640625 : Int) * 1429546481886029280239010502693616154511016068641 * 1195636433823438353087121 := rfl
  have hBridge15 : (q11EdgeS000G002082P06LogP2 * (q11EdgeS000G002082P06LogY ^ 2)) = N3.frac (49526922352429459112573733079717186995383686536768617640625) (1709217857587054561864247708168311122462164295405523522468434219189072561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1709217857587054561864247708168311122462164295405523522468434219189072561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1709217857587054561864247708168311122462164295405523522468434219189072561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49526922352429459112573733079717186995383686536768617640625 : Int) * 1709217857587054561864247708168311122462164295405523522468434219189072561 = (49526922352429459112573733079717186995383686536768617640625 : Int) * 1709217857587054561864247708168311122462164295405523522468434219189072561 := rfl
  have hBridge19 : (q11EdgeS000G002082P06LogP2 * (q11EdgeS000G002082P06LogY ^ 2)) = q11EdgeS000G002082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P06LogY ^ 2) 2 q11EdgeS000G002082P06LogP2 q11EdgeS000G002082P06LogP3 q11EdgeS000G002082P06LogP2_exact hBridge19
theorem q11EdgeS000G002082P06LogP4_exact : (q11EdgeS000G002082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G002082P06LogP4 := by
  have hBridge1 : q11EdgeS000G002082P06LogP4 = N3.frac (1818814698175948193644601743285297967451703176557596069058979100855709437890625) (2043603143872723441042328491536258996977202177673775738425910016950553452151078275837303223586881) := rfl
  have hBridge2 : q11EdgeS000G002082P06LogP3 = N3.frac (49526922352429459112573733079717186995383686536768617640625) (1709217857587054561864247708168311122462164295405523522468434219189072561) := rfl
  have hBridge3 : q11EdgeS000G002082P06LogY = N3.frac (-6060013015) (1093451614761) := rfl
  have hInt4 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6060013015 : Int) * (-6060013015 : Int) * (1195636433823438353087121 : Int) = (36723757741969390225 : Int) * 1093451614761 * 1093451614761 := rfl
  have hBridge8 : (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) = N3.frac (36723757741969390225) (1195636433823438353087121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P06LogY ^ 2) = (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) := pow_two q11EdgeS000G002082P06LogY
  have hBridge10 : (q11EdgeS000G002082P06LogY ^ 2) = N3.frac (36723757741969390225) (1195636433823438353087121) := hBridge9.trans hBridge8
  have hInt11 : (1709217857587054561864247708168311122462164295405523522468434219189072561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2043603143872723441042328491536258996977202177673775738425910016950553452151078275837303223586881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49526922352429459112573733079717186995383686536768617640625 : Int) * (36723757741969390225 : Int) * (2043603143872723441042328491536258996977202177673775738425910016950553452151078275837303223586881 : Int) = (1818814698175948193644601743285297967451703176557596069058979100855709437890625 : Int) * 1709217857587054561864247708168311122462164295405523522468434219189072561 * 1195636433823438353087121 := rfl
  have hBridge15 : (q11EdgeS000G002082P06LogP3 * (q11EdgeS000G002082P06LogY ^ 2)) = N3.frac (1818814698175948193644601743285297967451703176557596069058979100855709437890625) (2043603143872723441042328491536258996977202177673775738425910016950553452151078275837303223586881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2043603143872723441042328491536258996977202177673775738425910016950553452151078275837303223586881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2043603143872723441042328491536258996977202177673775738425910016950553452151078275837303223586881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1818814698175948193644601743285297967451703176557596069058979100855709437890625 : Int) * 2043603143872723441042328491536258996977202177673775738425910016950553452151078275837303223586881 = (1818814698175948193644601743285297967451703176557596069058979100855709437890625 : Int) * 2043603143872723441042328491536258996977202177673775738425910016950553452151078275837303223586881 := rfl
  have hBridge19 : (q11EdgeS000G002082P06LogP3 * (q11EdgeS000G002082P06LogY ^ 2)) = q11EdgeS000G002082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P06LogY ^ 2) 3 q11EdgeS000G002082P06LogP3 q11EdgeS000G002082P06LogP4 q11EdgeS000G002082P06LogP3_exact hBridge19
theorem q11EdgeS000G002082P06LogP5_exact : (q11EdgeS000G002082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G002082P06LogP5 := by
  have hBridge1 : q11EdgeS000G002082P06LogP5 = N3.frac (66793710353346697245868999781861040057654777809601357592412237119451278482631412419609541494140625) (2443406375090350068197553621048406512572620042797175221340854183707636439897120930490400684523222617296666737189105659601) := rfl
  have hBridge2 : q11EdgeS000G002082P06LogP4 = N3.frac (1818814698175948193644601743285297967451703176557596069058979100855709437890625) (2043603143872723441042328491536258996977202177673775738425910016950553452151078275837303223586881) := rfl
  have hBridge3 : q11EdgeS000G002082P06LogY = N3.frac (-6060013015) (1093451614761) := rfl
  have hInt4 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6060013015 : Int) * (-6060013015 : Int) * (1195636433823438353087121 : Int) = (36723757741969390225 : Int) * 1093451614761 * 1093451614761 := rfl
  have hBridge8 : (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) = N3.frac (36723757741969390225) (1195636433823438353087121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P06LogY ^ 2) = (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) := pow_two q11EdgeS000G002082P06LogY
  have hBridge10 : (q11EdgeS000G002082P06LogY ^ 2) = N3.frac (36723757741969390225) (1195636433823438353087121) := hBridge9.trans hBridge8
  have hInt11 : (2043603143872723441042328491536258996977202177673775738425910016950553452151078275837303223586881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2443406375090350068197553621048406512572620042797175221340854183707636439897120930490400684523222617296666737189105659601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1818814698175948193644601743285297967451703176557596069058979100855709437890625 : Int) * (36723757741969390225 : Int) * (2443406375090350068197553621048406512572620042797175221340854183707636439897120930490400684523222617296666737189105659601 : Int) = (66793710353346697245868999781861040057654777809601357592412237119451278482631412419609541494140625 : Int) * 2043603143872723441042328491536258996977202177673775738425910016950553452151078275837303223586881 * 1195636433823438353087121 := rfl
  have hBridge15 : (q11EdgeS000G002082P06LogP4 * (q11EdgeS000G002082P06LogY ^ 2)) = N3.frac (66793710353346697245868999781861040057654777809601357592412237119451278482631412419609541494140625) (2443406375090350068197553621048406512572620042797175221340854183707636439897120930490400684523222617296666737189105659601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2443406375090350068197553621048406512572620042797175221340854183707636439897120930490400684523222617296666737189105659601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2443406375090350068197553621048406512572620042797175221340854183707636439897120930490400684523222617296666737189105659601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66793710353346697245868999781861040057654777809601357592412237119451278482631412419609541494140625 : Int) * 2443406375090350068197553621048406512572620042797175221340854183707636439897120930490400684523222617296666737189105659601 = (66793710353346697245868999781861040057654777809601357592412237119451278482631412419609541494140625 : Int) * 2443406375090350068197553621048406512572620042797175221340854183707636439897120930490400684523222617296666737189105659601 := rfl
  have hBridge19 : (q11EdgeS000G002082P06LogP4 * (q11EdgeS000G002082P06LogY ^ 2)) = q11EdgeS000G002082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P06LogY ^ 2) 4 q11EdgeS000G002082P06LogP4 q11EdgeS000G002082P06LogP5 q11EdgeS000G002082P06LogP4_exact hBridge19
theorem q11EdgeS000G002082P06LogP6_exact : (q11EdgeS000G002082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G002082P06LogP6 := by
  have hBridge1 : q11EdgeS000G002082P06LogP6 = N3.frac (2452916037703576788147780645357226511222673957431206858041632482975390386682860292619215163120420571327479941650390625) (2921425684694480729687999843950828103663022142440952188837499081443181270963224697231645357909224290368639940717994985407835759928478151323098721) := rfl
  have hBridge2 : q11EdgeS000G002082P06LogP5 = N3.frac (66793710353346697245868999781861040057654777809601357592412237119451278482631412419609541494140625) (2443406375090350068197553621048406512572620042797175221340854183707636439897120930490400684523222617296666737189105659601) := rfl
  have hBridge3 : q11EdgeS000G002082P06LogY = N3.frac (-6060013015) (1093451614761) := rfl
  have hInt4 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6060013015 : Int) * (-6060013015 : Int) * (1195636433823438353087121 : Int) = (36723757741969390225 : Int) * 1093451614761 * 1093451614761 := rfl
  have hBridge8 : (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) = N3.frac (36723757741969390225) (1195636433823438353087121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P06LogY ^ 2) = (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) := pow_two q11EdgeS000G002082P06LogY
  have hBridge10 : (q11EdgeS000G002082P06LogY ^ 2) = N3.frac (36723757741969390225) (1195636433823438353087121) := hBridge9.trans hBridge8
  have hInt11 : (2443406375090350068197553621048406512572620042797175221340854183707636439897120930490400684523222617296666737189105659601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2921425684694480729687999843950828103663022142440952188837499081443181270963224697231645357909224290368639940717994985407835759928478151323098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66793710353346697245868999781861040057654777809601357592412237119451278482631412419609541494140625 : Int) * (36723757741969390225 : Int) * (2921425684694480729687999843950828103663022142440952188837499081443181270963224697231645357909224290368639940717994985407835759928478151323098721 : Int) = (2452916037703576788147780645357226511222673957431206858041632482975390386682860292619215163120420571327479941650390625 : Int) * 2443406375090350068197553621048406512572620042797175221340854183707636439897120930490400684523222617296666737189105659601 * 1195636433823438353087121 := rfl
  have hBridge15 : (q11EdgeS000G002082P06LogP5 * (q11EdgeS000G002082P06LogY ^ 2)) = N3.frac (2452916037703576788147780645357226511222673957431206858041632482975390386682860292619215163120420571327479941650390625) (2921425684694480729687999843950828103663022142440952188837499081443181270963224697231645357909224290368639940717994985407835759928478151323098721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2921425684694480729687999843950828103663022142440952188837499081443181270963224697231645357909224290368639940717994985407835759928478151323098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2921425684694480729687999843950828103663022142440952188837499081443181270963224697231645357909224290368639940717994985407835759928478151323098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2452916037703576788147780645357226511222673957431206858041632482975390386682860292619215163120420571327479941650390625 : Int) * 2921425684694480729687999843950828103663022142440952188837499081443181270963224697231645357909224290368639940717994985407835759928478151323098721 = (2452916037703576788147780645357226511222673957431206858041632482975390386682860292619215163120420571327479941650390625 : Int) * 2921425684694480729687999843950828103663022142440952188837499081443181270963224697231645357909224290368639940717994985407835759928478151323098721 := rfl
  have hBridge19 : (q11EdgeS000G002082P06LogP5 * (q11EdgeS000G002082P06LogY ^ 2)) = q11EdgeS000G002082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P06LogY ^ 2) 5 q11EdgeS000G002082P06LogP5 q11EdgeS000G002082P06LogP6 q11EdgeS000G002082P06LogP5_exact hBridge19
def q11EdgeS000G002082P06LogPositive : QI := ⟨((374968031819 : Rat) / 549755813888), ((93742007955 : Rat) / 137438953472)⟩
theorem q11EdgeS000G002082P06LogPositive_exact : logPos q11EdgeS000G002082P06LogArgument q11EdgeS000G002082P06LogK = q11EdgeS000G002082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G002082P06LogArgument q11EdgeS000G002082P06LogK q11EdgeS000G002082P06LogDown q11EdgeS000G002082P06LogUp q11EdgeS000G002082P06LogY q11EdgeS000G002082P06LogH0 q11EdgeS000G002082P06LogP6 q11EdgeS000G002082P06LogPositive
    q11EdgeS000G002082P06LogDown_exact q11EdgeS000G002082P06LogUp_exact q11EdgeS000G002082P06LogY_exact q11EdgeS000G002082P06LogH0_exact q11EdgeS000G002082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P06LogDown = N3.frac (543695800873) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G002082P06LogUp = N3.frac (1087391601747) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082P06LogY = N3.frac (-6060013015) (1093451614761) := rfl
  have hBridge7 : q11EdgeS000G002082P06LogH0 = N3.frac (331824016172222844594710631436325786987822711660912122312033372901564933688296671451259595657020948261602534740564397956) (331820618839430256174976417673240390596281734207023795490733284207209886899609015251782809009326528274855976655310645131) := rfl
  have hBridge8 : q11EdgeS000G002082P06LogP6 = N3.frac (2452916037703576788147780645357226511222673957431206858041632482975390386682860292619215163120420571327479941650390625) (2921425684694480729687999843950828103663022142440952188837499081443181270963224697231645357909224290368639940717994985407835759928478151323098721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (543695800873 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 543695800872 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G002082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1093451614761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1093451614760 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6060013015 : Int) * 1 < (0 : Int) * 1093451614761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6060013014 rfl
  have hBridge16 : q11EdgeS000G002082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G002082P06LogY) = N3.frac (6060013015) (1093451614761) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6060013015) (1093451614761))
  have hInt18 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (331820618839430256174976417673240390596281734207023795490733284207209886899609015251782809009326528274855976655310645131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (362829791480969311391767855265899883556830621911159579047293340028342390548821657626614989495308551051255391308461144824564592378691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6060013015 : Int) * (331824016172222844594710631436325786987822711660912122312033372901564933688296671451259595657020948261602534740564397956 : Int) * (362829791480969311391767855265899883556830621911159579047293340028342390548821657626614989495308551051255391308461144824564592378691 : Int) = (-2010857856693240919724268826663002412926323279177719727982194130897831812018689782175812087825184422592952985284809900058999397340 : Int) * 1093451614761 * 331820618839430256174976417673240390596281734207023795490733284207209886899609015251782809009326528274855976655310645131 := rfl
  have hBridge22 : (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogH0) = N3.frac (-2010857856693240919724268826663002412926323279177719727982194130897831812018689782175812087825184422592952985284809900058999397340) (362829791480969311391767855265899883556830621911159579047293340028342390548821657626614989495308551051255391308461144824564592378691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (362829791480969311391767855265899883556830621911159579047293340028342390548821657626614989495308551051255391308461144824564592378691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (362829791480969311391767855265899883556830621911159579047293340028342390548821657626614989495308551051255391308461144824564592378691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2010857856693240919724268826663002412926323279177719727982194130897831812018689782175812087825184422592952985284809900058999397340 : Int) * (362829791480969311391767855265899883556830621911159579047293340028342390548821657626614989495308551051255391308461144824564592378691 : Int) = (-4021715713386481839448537653326004825852646558355439455964388261795663624037379564351624175650368845185905970569619800117998794680 : Int) * 1 * 362829791480969311391767855265899883556830621911159579047293340028342390548821657626614989495308551051255391308461144824564592378691 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogH0)) = N3.frac (-4021715713386481839448537653326004825852646558355439455964388261795663624037379564351624175650368845185905970569619800117998794680) (362829791480969311391767855265899883556830621911159579047293340028342390548821657626614989495308551051255391308461144824564592378691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2921425684694480729687999843950828103663022142440952188837499081443181270963224697231645357909224290368639940717994985407835759928478151323098721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3194437632333439996821740981092349007833471060657356920978760770032900811007570327035617943074731083160513683133490930524498643836073972433550405115663820681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6060013015 : Int) * (2452916037703576788147780645357226511222673957431206858041632482975390386682860292619215163120420571327479941650390625 : Int) * (3194437632333439996821740981092349007833471060657356920978760770032900811007570327035617943074731083160513683133490930524498643836073972433550405115663820681 : Int) = (14864703113185906048227448454229891982312447745134669526889550258677631668004016050699152327595096674518264273552807767333984375 : Int) * 1093451614761 * 2921425684694480729687999843950828103663022142440952188837499081443181270963224697231645357909224290368639940717994985407835759928478151323098721 := rfl
  have hBridge32 : ((-q11EdgeS000G002082P06LogY) * q11EdgeS000G002082P06LogP6) = N3.frac (14864703113185906048227448454229891982312447745134669526889550258677631668004016050699152327595096674518264273552807767333984375) (3194437632333439996821740981092349007833471060657356920978760770032900811007570327035617943074731083160513683133490930524498643836073972433550405115663820681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1093451614761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6060013015 : Int) * (-6060013015 : Int) * (1195636433823438353087121 : Int) = (36723757741969390225 : Int) * 1093451614761 * 1093451614761 := rfl
  have hBridge37 : (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) = N3.frac (36723757741969390225) (1195636433823438353087121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G002082P06LogY ^ 2) = (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogY) := pow_two q11EdgeS000G002082P06LogY
  have hBridge39 : (q11EdgeS000G002082P06LogY ^ 2) = N3.frac (36723757741969390225) (1195636433823438353087121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1195636433823438353087121 - (36723757741969390225 : Int) * 1) * (1195636433823438353087121 : Int) = (1195599710065696383696896 : Int) * 1 * 1195636433823438353087121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G002082P06LogY ^ 2)) = N3.frac (1195599710065696383696896) (1195636433823438353087121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3194437632333439996821740981092349007833471060657356920978760770032900811007570327035617943074731083160513683133490930524498643836073972433550405115663820681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1195636433823438353087121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3194339515756851157977487781778823442218136181024783235699486493594869912939836818700631793426124683417168584192016068083821797867290113965995420249495699456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1195599710065696383696896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (14864703113185906048227448454229891982312447745134669526889550258677631668004016050699152327595096674518264273552807767333984375 : Int) * 1195636433823438353087121 * (3194339515756851157977487781778823442218136181024783235699486493594869912939836818700631793426124683417168584192016068083821797867290113965995420249495699456 : Int) = (14864703113185906048227448454229891982312447745134669526889550258677631668004016050699152327595096674518264273552807767333984375 : Int) * 3194437632333439996821740981092349007833471060657356920978760770032900811007570327035617943074731083160513683133490930524498643836073972433550405115663820681 * (1195599710065696383696896 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G002082P06LogY) * q11EdgeS000G002082P06LogP6) / ((1 : Rat) - (q11EdgeS000G002082P06LogY ^ 2))) = N3.frac (14864703113185906048227448454229891982312447745134669526889550258677631668004016050699152327595096674518264273552807767333984375) (3194339515756851157977487781778823442218136181024783235699486493594869912939836818700631793426124683417168584192016068083821797867290113965995420249495699456) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3194339515756851157977487781778823442218136181024783235699486493594869912939836818700631793426124683417168584192016068083821797867290113965995420249495699456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1597169757878425578988743890889411721109068090512391617849743246797434956469918409350315896713062341708584292096008034041910898933645056982997710124747849728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (14864703113185906048227448454229891982312447745134669526889550258677631668004016050699152327595096674518264273552807767333984375 : Int) * (1597169757878425578988743890889411721109068090512391617849743246797434956469918409350315896713062341708584292096008034041910898933645056982997710124747849728 : Int) = (14864703113185906048227448454229891982312447745134669526889550258677631668004016050699152327595096674518264273552807767333984375 : Int) * 1 * 3194339515756851157977487781778823442218136181024783235699486493594869912939836818700631793426124683417168584192016068083821797867290113965995420249495699456 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G002082P06LogY) * q11EdgeS000G002082P06LogP6) / ((1 : Rat) - (q11EdgeS000G002082P06LogY ^ 2)))) = N3.frac (14864703113185906048227448454229891982312447745134669526889550258677631668004016050699152327595096674518264273552807767333984375) (1597169757878425578988743890889411721109068090512391617849743246797434956469918409350315896713062341708584292096008034041910898933645056982997710124747849728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G002082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G002082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G002082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G002082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1087391601747 : Int) * 549755813888 - (543695800873 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G002082P06LogUp - q11EdgeS000G002082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087391601746 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (543695800873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1087391601746 : Int) = (1 : Int) * 1099511627776 * (543695800873 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G002082P06LogUp - q11EdgeS000G002082P06LogDown) / q11EdgeS000G002082P06LogDown) = N3.frac (1) (1087391601746) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (362829791480969311391767855265899883556830621911159579047293340028342390548821657626614989495308551051255391308461144824564592378691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1597169757878425578988743890889411721109068090512391617849743246797434956469918409350315896713062341708584292096008034041910898933645056982997710124747849728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (17568867336662681368876182799783528932199748995636307796347175714771784521169102502853474863843685758794427213056088374461019888270095626812974811372226347008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4021715713386481839448537653326004825852646558355439455964388261795663624037379564351624175650368845185905970569619800117998794680 : Int) * 1597169757878425578988743890889411721109068090512391617849743246797434956469918409350315896713062341708584292096008034041910898933645056982997710124747849728 - (14864703113185906048227448454229891982312447745134669526889550258677631668004016050699152327595096674518264273552807767333984375 : Int) * 362829791480969311391767855265899883556830621911159579047293340028342390548821657626614989495308551051255391308461144824564592378691) * (17568867336662681368876182799783528932199748995636307796347175714771784521169102502853474863843685758794427213056088374461019888270095626812974811372226347008 : Int) = (-194738666706107085843552198717855358508699726611272924134348466489556882315636601810572823934218465736740994758928004779673051781711448288871560924195015965 : Int) * 362829791480969311391767855265899883556830621911159579047293340028342390548821657626614989495308551051255391308461144824564592378691 * 1597169757878425578988743890889411721109068090512391617849743246797434956469918409350315896713062341708584292096008034041910898933645056982997710124747849728 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P06LogY) * q11EdgeS000G002082P06LogP6) / ((1 : Rat) - (q11EdgeS000G002082P06LogY ^ 2))))) = N3.frac (-194738666706107085843552198717855358508699726611272924134348466489556882315636601810572823934218465736740994758928004779673051781711448288871560924195015965) (17568867336662681368876182799783528932199748995636307796347175714771784521169102502853474863843685758794427213056088374461019888270095626812974811372226347008) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G002082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (17568867336662681368876182799783528932199748995636307796347175714771784521169102502853474863843685758794427213056088374461019888270095626812974811372226347008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8377488773661938366354075813190235582446932313745645425962055070291416416725684405733811790391772155186856848266643702726850456366584599882590680776704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-194738666706107085843552198717855358508699726611272924134348466489556882315636601810572823934218465736740994758928004779673051781711448288871560924195015965 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 17568867336662681368876182799783528932199748995636307796347175714771784521169102502853474863843685758794427213056088374461019888270095626812974811372226347008) * (8377488773661938366354075813190235582446932313745645425962055070291416416725684405733811790391772155186856848266643702726850456366584599882590680776704000000000000000000000 : Int) = (5713974091211960779745733025249890147533707120410264108813771263596562685996213971338529357280919259465389726551065830478068967204042795042831316763622927250549855077530943 : Int) * 17568867336662681368876182799783528932199748995636307796347175714771784521169102502853474863843685758794427213056088374461019888270095626812974811372226347008 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P06LogY) * q11EdgeS000G002082P06LogP6) / ((1 : Rat) - (q11EdgeS000G002082P06LogY ^ 2))))) + ((q11EdgeS000G002082P06LogK : Rat) * L2.lo)) = N3.frac (5713974091211960779745733025249890147533707120410264108813771263596562685996213971338529357280919259465389726551065830478068967204042795042831316763622927250549855077530943) (8377488773661938366354075813190235582446932313745645425962055070291416416725684405733811790391772155186856848266643702726850456366584599882590680776704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (362829791480969311391767855265899883556830621911159579047293340028342390548821657626614989495308551051255391308461144824564592378691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1597169757878425578988743890889411721109068090512391617849743246797434956469918409350315896713062341708584292096008034041910898933645056982997710124747849728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (17568867336662681368876182799783528932199748995636307796347175714771784521169102502853474863843685758794427213056088374461019888270095626812974811372226347008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4021715713386481839448537653326004825852646558355439455964388261795663624037379564351624175650368845185905970569619800117998794680 : Int) * 1597169757878425578988743890889411721109068090512391617849743246797434956469918409350315896713062341708584292096008034041910898933645056982997710124747849728 + (14864703113185906048227448454229891982312447745134669526889550258677631668004016050699152327595096674518264273552807767333984375 : Int) * 362829791480969311391767855265899883556830621911159579047293340028342390548821657626614989495308551051255391308461144824564592378691) * (17568867336662681368876182799783528932199748995636307796347175714771784521169102502853474863843685758794427213056088374461019888270095626812974811372226347008 : Int) = (-194738666706107085843552198390831890018609793550269058141290842878683031922673872219002718243310569040652641643546653572580924942309634270709790042847359715 : Int) * 362829791480969311391767855265899883556830621911159579047293340028342390548821657626614989495308551051255391308461144824564592378691 * 1597169757878425578988743890889411721109068090512391617849743246797434956469918409350315896713062341708584292096008034041910898933645056982997710124747849728 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P06LogY) * q11EdgeS000G002082P06LogP6) / ((1 : Rat) - (q11EdgeS000G002082P06LogY ^ 2))))) = N3.frac (-194738666706107085843552198390831890018609793550269058141290842878683031922673872219002718243310569040652641643546653572580924942309634270709790042847359715) (17568867336662681368876182799783528932199748995636307796347175714771784521169102502853474863843685758794427213056088374461019888270095626812974811372226347008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (17568867336662681368876182799783528932199748995636307796347175714771784521169102502853474863843685758794427213056088374461019888270095626812974811372226347008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087391601746 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (17568867336662681368876182799783528932199748995636307796347175714771784521169102502853474863843685758794427213056088374461019888270095626812974811372226347008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-194738666706107085843552198390831890018609793550269058141290842878683031922673872219002718243310569040652641643546653572580924942309634270709790042847359715 : Int) * 1087391601746 + (1 : Int) * 17568867336662681368876182799783528932199748995636307796347175714771784521169102502853474863843685758794427213056088374461019888270095626812974811372226347008) * (17568867336662681368876182799783528932199748995636307796347175714771784521169102502853474863843685758794427213056088374461019888270095626812974811372226347008 : Int) = (-194738666689950195070759075766397977987726054402130760546397852905554661957622044926803098482892207557859113893436272214693515729667561807581477201189450467 : Int) * 17568867336662681368876182799783528932199748995636307796347175714771784521169102502853474863843685758794427213056088374461019888270095626812974811372226347008 * 1087391601746 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P06LogY) * q11EdgeS000G002082P06LogP6) / ((1 : Rat) - (q11EdgeS000G002082P06LogY ^ 2))))) + ((q11EdgeS000G002082P06LogUp - q11EdgeS000G002082P06LogDown) / q11EdgeS000G002082P06LogDown)) = N3.frac (-194738666689950195070759075766397977987726054402130760546397852905554661957622044926803098482892207557859113893436272214693515729667561807581477201189450467) (17568867336662681368876182799783528932199748995636307796347175714771784521169102502853474863843685758794427213056088374461019888270095626812974811372226347008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G002082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17568867336662681368876182799783528932199748995636307796347175714771784521169102502853474863843685758794427213056088374461019888270095626812974811372226347008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8377488773661938366354075813190235582446932313745645425962055070291416416725684405733811790391772155186856848266643702726850456366584599882590680776704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-194738666689950195070759075766397977987726054402130760546397852905554661957622044926803098482892207557859113893436272214693515729667561807581477201189450467 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 17568867336662681368876182799783528932199748995636307796347175714771784521169102502853474863843685758794427213056088374461019888270095626812974811372226347008) * (8377488773661938366354075813190235582446932313745645425962055070291416416725684405733811790391772155186856848266643702726850456366584599882590680776704000000000000000000000 : Int) = (5713974091219664985635607478931893198285321621890808052466949651514862612827631881246128572775311349634216476223638642712839724528786053927142565357561593176917125934088897 : Int) * 17568867336662681368876182799783528932199748995636307796347175714771784521169102502853474863843685758794427213056088374461019888270095626812974811372226347008 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P06LogY) * q11EdgeS000G002082P06LogP6) / ((1 : Rat) - (q11EdgeS000G002082P06LogY ^ 2))))) + ((q11EdgeS000G002082P06LogUp - q11EdgeS000G002082P06LogDown) / q11EdgeS000G002082P06LogDown)) + ((q11EdgeS000G002082P06LogK : Rat) * L2.hi)) = N3.frac (5713974091219664985635607478931893198285321621890808052466949651514862612827631881246128572775311349634216476223638642712839724528786053927142565357561593176917125934088897) (8377488773661938366354075813190235582446932313745645425962055070291416416725684405733811790391772155186856848266643702726850456366584599882590680776704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8377488773661938366354075813190235582446932313745645425962055070291416416725684405733811790391772155186856848266643702726850456366584599882590680776704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749936063638 : Int) * 8377488773661938366354075813190235582446932313745645425962055070291416416725684405733811790391772155186856848266643702726850456366584599882590680776704000000000000000000000 ≤ (5713974091211960779745733025249890147533707120410264108813771263596562685996213971338529357280919259465389726551065830478068967204042795042831316763622927250549855077530943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6783304570357172901518513721836480390898192910236281915064785939369195712123732242347852356612064631500095815839604422667922351246912627296486752436947347336945820938272768 rfl
  have hInt115 : (5713974091211960779745733025249890147533707120410264108813771263596562685996213971338529357280919259465389726551065830478068967204042795042831316763622927250549855077530943 : Int) * 1099511627776 < ((749936063638 : Int)+1) * 8377488773661938366354075813190235582446932313745645425962055070291416416725684405733811790391772155186856848266643702726850456366584599882590680776704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1594184203304765464835562091353755191548739403509363510897269130922220704601952163385959433779707523686761032427039280058928105119671972586103928339756652663054179061727231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P06LogY) * q11EdgeS000G002082P06LogP6) / ((1 : Rat) - (q11EdgeS000G002082P06LogY ^ 2))))) + ((q11EdgeS000G002082P06LogK : Rat) * L2.lo))) = N3.frac (749936063638) 1099511627776 := root129_rdn_cert (749936063638 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8377488773661938366354075813190235582446932313745645425962055070291416416725684405733811790391772155186856848266643702726850456366584599882590680776704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749936063640 : Int)-1) * 8377488773661938366354075813190235582446932313745645425962055070291416416725684405733811790391772155186856848266643702726850456366584599882590680776704000000000000000000000 < (5713974091219664985635607478931893198285321621890808052466949651514862612827631881246128572775311349634216476223638642712839724528786053927142565357561593176917125934088897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6876679755392541699342328916751845591370894076495229785256255518071783356022179017073688227325958660935046769707764372273807512052362637562389891466188285241667627958403071 rfl
  have hInt119 : (5713974091219664985635607478931893198285321621890808052466949651514862612827631881246128572775311349634216476223638642712839724528786053927142565357561593176917125934088897 : Int) * 1099511627776 ≤ (749936063640 : Int) * 8377488773661938366354075813190235582446932313745645425962055070291416416725684405733811790391772155186856848266643702726850456366584599882590680776704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1500809018269396667011746896438389991076038237250415640705799552219633060703505388660123563065813494251810078558879330453042944314221962320200789310515714758332372041596928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P06LogY) * q11EdgeS000G002082P06LogP6) / ((1 : Rat) - (q11EdgeS000G002082P06LogY ^ 2))))) + ((q11EdgeS000G002082P06LogUp - q11EdgeS000G002082P06LogDown) / q11EdgeS000G002082P06LogDown)) + ((q11EdgeS000G002082P06LogK : Rat) * L2.hi))) = N3.frac (749936063640) 1099511627776 := root129_rup_cert (749936063640 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G002082P06LogPositive.lo = N3.frac (374968031819) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G002082P06LogPositive.hi = N3.frac (93742007955) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749936063638 : Int) * 549755813888 = (374968031819 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P06LogY) * q11EdgeS000G002082P06LogP6) / ((1 : Rat) - (q11EdgeS000G002082P06LogY ^ 2))))) + ((q11EdgeS000G002082P06LogK : Rat) * L2.lo))) = q11EdgeS000G002082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749936063640 : Int) * 137438953472 = (93742007955 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G002082P06LogY * q11EdgeS000G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P06LogY) * q11EdgeS000G002082P06LogP6) / ((1 : Rat) - (q11EdgeS000G002082P06LogY ^ 2))))) + ((q11EdgeS000G002082P06LogUp - q11EdgeS000G002082P06LogDown) / q11EdgeS000G002082P06LogDown)) + ((q11EdgeS000G002082P06LogK : Rat) * L2.hi))) = q11EdgeS000G002082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G002082P06LogValue : QI := ⟨((374968031819 : Rat) / 549755813888), ((93742007955 : Rat) / 137438953472)⟩
theorem q11EdgeS000G002082P06LogValue_exact : logI q11EdgeS000G002082P06LogArgument = q11EdgeS000G002082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G002082P06LogArgument q11EdgeS000G002082P06LogK q11EdgeS000G002082P06LogPositive q11EdgeS000G002082P06LogValue q11EdgeS000G002082P06LogK_exact q11EdgeS000G002082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P06LogArgument = N3.frac (3090575540438937023615105439416223570188641) (1562511489776998830916296564343866025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562511489776998830916296564343866025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562511489776998830916296564343866024999999 rfl
  have hInt7 : (0 : Int) * 1562511489776998830916296564343866025000000 < (3090575540438937023615105439416223570188641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3090575540438937023615105439416223570188640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G002082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082P06LogPositive.lo = N3.frac (374968031819) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G002082P06LogPositive.hi = N3.frac (93742007955) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G002082P06LogValue.lo = N3.frac (374968031819) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G002082P06LogValue.hi = N3.frac (93742007955) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (374968031819 : Int) * 549755813888 = (374968031819 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G002082P06LogPositive.lo = q11EdgeS000G002082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (93742007955 : Int) * 137438953472 = (93742007955 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G002082P06LogPositive.hi = q11EdgeS000G002082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G002082P06AtanMagnitude : Rat := ((1757994713793116334129 : Rat) / 5488780775000000000)
def q11EdgeS000G002082P06AtanReduced : Rat := ((5488780775000000000 : Rat) / 1757994713793116334129)
def q11EdgeS000G002082P06AtanRatio : Rat := ((5488780775000000000 : Rat) / 1757994713793116334129)
def q11EdgeS000G002082P06AtanDown : Rat := ((214554765 : Rat) / 68719476736)
def q11EdgeS000G002082P06AtanUp : Rat := ((3432876241 : Rat) / 1099511627776)
def q11EdgeS000G002082P06AtanIndex : Nat := 0
theorem q11EdgeS000G002082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G002082P06AtanArgument = q11EdgeS000G002082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G002082P06AtanArgument = N3.frac (1757994713793116334129) (5488780775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (0 : Int) * 5488780775000000000 ≤ (1757994713793116334129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757994713793116334129 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G002082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G002082P06AtanMagnitude = N3.frac (1757994713793116334129) (5488780775000000000) := rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1757994713793116334129 : Int) * 5488780775000000000 = (1757994713793116334129 : Int) * 5488780775000000000 := rfl
  have hBridge11 : q11EdgeS000G002082P06AtanArgument = q11EdgeS000G002082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G002082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G002082P06AtanMagnitude = q11EdgeS000G002082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G002082P06AtanMagnitude = N3.frac (1757994713793116334129) (5488780775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (1 : Int) * 5488780775000000000 < (1757994713793116334129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1752505933018116334128 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G002082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1757994713793116334129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1757994713793116334129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5488780775000000000 * (1757994713793116334129 : Int) = (5488780775000000000 : Int) * 1 * (1757994713793116334129 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G002082P06AtanMagnitude) = N3.frac (5488780775000000000) (1757994713793116334129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G002082P06AtanReduced = N3.frac (5488780775000000000) (1757994713793116334129) := rfl
  have hInt14 : (1757994713793116334129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1757994713793116334129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5488780775000000000 : Int) * 1757994713793116334129 = (5488780775000000000 : Int) * 1757994713793116334129 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G002082P06AtanMagnitude) = q11EdgeS000G002082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G002082P06AtanIndex_exact : atIdx q11EdgeS000G002082P06AtanReduced = q11EdgeS000G002082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G002082P06AtanReduced = N3.frac (5488780775000000000) (1757994713793116334129) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1757994713793116334129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1757994713793116334128 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5488780775000000000 : Int) * 8 < (1 : Int) * 1757994713793116334129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1714084467593116334128 rfl
  have hBridge13 : q11EdgeS000G002082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G002082P06AtanIndex]
theorem q11EdgeS000G002082P06AtanRatio_exact : (q11EdgeS000G002082P06AtanReduced - (q11EdgeS000G002082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G002082P06AtanReduced * ((q11EdgeS000G002082P06AtanIndex : Rat) / 4)) = q11EdgeS000G002082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G002082P06AtanReduced = N3.frac (5488780775000000000) (1757994713793116334129) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G002082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G002082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G002082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G002082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1757994713793116334129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1757994713793116334129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5488780775000000000 : Int) * 1 - (0 : Int) * 1757994713793116334129) * (1757994713793116334129 : Int) = (5488780775000000000 : Int) * 1757994713793116334129 * 1 := rfl
  have hBridge16 : (q11EdgeS000G002082P06AtanReduced - ((q11EdgeS000G002082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (5488780775000000000) (1757994713793116334129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1757994713793116334129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5488780775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1757994713793116334129 * 1 := rfl
  have hBridge22 : (q11EdgeS000G002082P06AtanReduced * ((q11EdgeS000G002082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G002082P06AtanReduced * ((q11EdgeS000G002082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1757994713793116334129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1757994713793116334129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5488780775000000000 : Int) * 1 * (1757994713793116334129 : Int) = (5488780775000000000 : Int) * 1757994713793116334129 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082P06AtanReduced - ((q11EdgeS000G002082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082P06AtanReduced * ((q11EdgeS000G002082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5488780775000000000) (1757994713793116334129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G002082P06AtanRatio = N3.frac (5488780775000000000) (1757994713793116334129) := rfl
  have hInt35 : (1757994713793116334129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1757994713793116334129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5488780775000000000 : Int) * 1757994713793116334129 = (5488780775000000000 : Int) * 1757994713793116334129 := rfl
  have hBridge38 : ((q11EdgeS000G002082P06AtanReduced - ((q11EdgeS000G002082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082P06AtanReduced * ((q11EdgeS000G002082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G002082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G002082P06AtanDown_exact : rdn q11EdgeS000G002082P06AtanRatio = q11EdgeS000G002082P06AtanDown := by
  have hBridge1 : q11EdgeS000G002082P06AtanRatio = N3.frac (5488780775000000000) (1757994713793116334129) := rfl
  have hInt2 : 0 < (1757994713793116334129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3432876240 : Int) * 1757994713793116334129 ≤ (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1399875467412654805040 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 < ((3432876240 : Int)+1) * 1757994713793116334129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358119246380461529088 rfl
  have hBridge5 : (rdn q11EdgeS000G002082P06AtanRatio) = N3.frac (3432876240) 1099511627776 := root129_rdn_cert (3432876240 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082P06AtanDown = N3.frac (214554765) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3432876240 : Int) * 68719476736 = (214554765 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G002082P06AtanRatio) = q11EdgeS000G002082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G002082P06AtanUp_exact : rup q11EdgeS000G002082P06AtanRatio = q11EdgeS000G002082P06AtanUp := by
  have hBridge1 : q11EdgeS000G002082P06AtanRatio = N3.frac (5488780775000000000) (1757994713793116334129) := rfl
  have hInt2 : 0 < (1757994713793116334129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3432876241 : Int)-1) * 1757994713793116334129 < (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1399875467412654805039 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 ≤ (3432876241 : Int) * 1757994713793116334129 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358119246380461529089 rfl
  have hBridge5 : (rup q11EdgeS000G002082P06AtanRatio) = N3.frac (3432876241) 1099511627776 := root129_rup_cert (3432876241 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082P06AtanUp = N3.frac (3432876241) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3432876241 : Int) * 1099511627776 = (3432876241 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G002082P06AtanRatio) = q11EdgeS000G002082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G002082P06AtanH0 : Rat := ((180837191273283821440045409744859111989235414713565659841233038155568985809196397924601725943723127372310069377 : Rat) / (77 * 2 ^ 360))
def q11EdgeS000G002082P06AtanH1 : Rat := ((38293665231236316995747944636014137442692419413490888787382439860861519479126941801985717 : Rat) / (231 * 2 ^ 288))
def q11EdgeS000G002082P06AtanH2 : Rat := ((8108989996629328637870765298354137783631077464995306176402350825397 : Rat) / (385 * 2 ^ 216))
def q11EdgeS000G002082P06AtanH3 : Rat := ((245306337321636336149406630499227073159484151 : Rat) / (77 * 2 ^ 144))
def q11EdgeS000G002082P06AtanH4 : Rat := ((51945617007841439503631 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G002082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082P06AtanP1 : Rat := ((46033747184205225 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G002082P06AtanP2 : Rat := ((2119105879819322481387714917300625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G002082P06AtanP3 : Rat := ((97550384328165472210555534442725232769093020765625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G002082P06AtanP4 : Rat := ((4490609729884824815882438847762828952825988652798680482936625390625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G002082P06AtanP5 : Rat := ((206719593008450140394277150956093805519559150559630924921570248328257162695791015625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G002082P06AtanP6 : Rat := ((9516077482572791767054619627603041655780814055233593640861250096406118125088366090394087461181640625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G002082P06AtanH6_exact : hsum (-q11EdgeS000G002082P06AtanDown ^ 2) 6 0 = q11EdgeS000G002082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G002082P06AtanDown = N3.frac (214554765) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (214554765 : Int) * (214554765 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46033747184205225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P06AtanDown ^ 2) = (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) := pow_two q11EdgeS000G002082P06AtanDown
  have hBridge8 : (q11EdgeS000G002082P06AtanDown ^ 2) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P06AtanDown ^ 2)) = N3.frac (-46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G002082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G002082P06AtanH5_exact : hsum (-q11EdgeS000G002082P06AtanDown ^ 2) 5 1 = q11EdgeS000G002082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G002082P06AtanDown = N3.frac (214554765) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (214554765 : Int) * (214554765 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46033747184205225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P06AtanDown ^ 2) = (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) := pow_two q11EdgeS000G002082P06AtanDown
  have hBridge8 : (q11EdgeS000G002082P06AtanDown ^ 2) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P06AtanDown ^ 2)) = N3.frac (-46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-46033747184205225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P06AtanDown ^ 2)) * q11EdgeS000G002082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082P06AtanDown ^ 2)) * q11EdgeS000G002082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082P06AtanDown ^ 2)) * q11EdgeS000G002082P06AtanH6)) = q11EdgeS000G002082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P06AtanDown ^ 2) 5 0 q11EdgeS000G002082P06AtanH6 q11EdgeS000G002082P06AtanH5 q11EdgeS000G002082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_98b3a7f8aea8ce0e : q11EdgeS000G002082P06AtanH4 = N3.frac (51945617007841439503631) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G002082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P06AtanH4_exact : hsum (-q11EdgeS000G002082P06AtanDown ^ 2) 4 2 = q11EdgeS000G002082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G002082P06AtanDown = N3.frac (214554765) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (214554765 : Int) * (214554765 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46033747184205225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P06AtanDown ^ 2) = (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) := pow_two q11EdgeS000G002082P06AtanDown
  have hBridge8 : (q11EdgeS000G002082P06AtanDown ^ 2) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P06AtanDown ^ 2)) = N3.frac (-46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P06AtanH4 = N3.frac (51945617007841439503631) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_98b3a7f8aea8ce0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-46033747184205225 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-46033747184205225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P06AtanDown ^ 2)) * q11EdgeS000G002082P06AtanH5) = N3.frac (-46033747184205225) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-46033747184205225 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51945617007841439503631 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082P06AtanDown ^ 2)) * q11EdgeS000G002082P06AtanH5)) = N3.frac (51945617007841439503631) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51945617007841439503631 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51945617007841439503631 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082P06AtanDown ^ 2)) * q11EdgeS000G002082P06AtanH5)) = q11EdgeS000G002082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P06AtanDown ^ 2) 4 1 q11EdgeS000G002082P06AtanH5 q11EdgeS000G002082P06AtanH4 q11EdgeS000G002082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aa345ef0e8c23670 : q11EdgeS000G002082P06AtanH3 = N3.frac (245306337321636336149406630499227073159484151) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G002082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P06AtanH3_exact : hsum (-q11EdgeS000G002082P06AtanDown ^ 2) 3 3 = q11EdgeS000G002082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G002082P06AtanDown = N3.frac (214554765) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (214554765 : Int) * (214554765 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46033747184205225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P06AtanDown ^ 2) = (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) := pow_two q11EdgeS000G002082P06AtanDown
  have hBridge8 : (q11EdgeS000G002082P06AtanDown ^ 2) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P06AtanDown ^ 2)) = N3.frac (-46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P06AtanH3 = N3.frac (245306337321636336149406630499227073159484151) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_aa345ef0e8c23670
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P06AtanH4 = N3.frac (51945617007841439503631) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_98b3a7f8aea8ce0e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-46033747184205225 : Int) * (51945617007841439503631 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-265694600074058212324357129271915185775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P06AtanDown ^ 2)) * q11EdgeS000G002082P06AtanH4) = N3.frac (-265694600074058212324357129271915185775) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-265694600074058212324357129271915185775 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (245306337321636336149406630499227073159484151 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082P06AtanDown ^ 2)) * q11EdgeS000G002082P06AtanH4)) = N3.frac (245306337321636336149406630499227073159484151) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (245306337321636336149406630499227073159484151 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (245306337321636336149406630499227073159484151 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082P06AtanDown ^ 2)) * q11EdgeS000G002082P06AtanH4)) = q11EdgeS000G002082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P06AtanDown ^ 2) 3 2 q11EdgeS000G002082P06AtanH4 q11EdgeS000G002082P06AtanH3 q11EdgeS000G002082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c2e7290d7ba5307e : q11EdgeS000G002082P06AtanH2 = N3.frac (8108989996629328637870765298354137783631077464995306176402350825397) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G002082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P06AtanH2_exact : hsum (-q11EdgeS000G002082P06AtanDown ^ 2) 2 4 = q11EdgeS000G002082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G002082P06AtanDown = N3.frac (214554765) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (214554765 : Int) * (214554765 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46033747184205225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P06AtanDown ^ 2) = (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) := pow_two q11EdgeS000G002082P06AtanDown
  have hBridge8 : (q11EdgeS000G002082P06AtanDown ^ 2) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P06AtanDown ^ 2)) = N3.frac (-46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P06AtanH2 = N3.frac (8108989996629328637870765298354137783631077464995306176402350825397) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c2e7290d7ba5307e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P06AtanH3 = N3.frac (245306337321636336149406630499227073159484151) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_aa345ef0e8c23670
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-46033747184205225 : Int) * (245306337321636336149406630499227073159484151 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-11292369914947573784566657697100984768976169395078035918888975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P06AtanDown ^ 2)) * q11EdgeS000G002082P06AtanH3) = N3.frac (-11292369914947573784566657697100984768976169395078035918888975) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-11292369914947573784566657697100984768976169395078035918888975 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8108989996629328637870765298354137783631077464995306176402350825397 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082P06AtanDown ^ 2)) * q11EdgeS000G002082P06AtanH3)) = N3.frac (8108989996629328637870765298354137783631077464995306176402350825397) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8108989996629328637870765298354137783631077464995306176402350825397 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8108989996629328637870765298354137783631077464995306176402350825397 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082P06AtanDown ^ 2)) * q11EdgeS000G002082P06AtanH3)) = q11EdgeS000G002082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P06AtanDown ^ 2) 2 3 q11EdgeS000G002082P06AtanH3 q11EdgeS000G002082P06AtanH2 q11EdgeS000G002082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_47cff142d836f16e : q11EdgeS000G002082P06AtanH1 = N3.frac (38293665231236316995747944636014137442692419413490888787382439860861519479126941801985717) (((231 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G002082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P06AtanH1_exact : hsum (-q11EdgeS000G002082P06AtanDown ^ 2) 1 5 = q11EdgeS000G002082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G002082P06AtanDown = N3.frac (214554765) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (214554765 : Int) * (214554765 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46033747184205225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P06AtanDown ^ 2) = (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) := pow_two q11EdgeS000G002082P06AtanDown
  have hBridge8 : (q11EdgeS000G002082P06AtanDown ^ 2) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P06AtanDown ^ 2)) = N3.frac (-46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P06AtanH1 = N3.frac (38293665231236316995747944636014137442692419413490888787382439860861519479126941801985717) (((231 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_47cff142d836f16e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P06AtanH2 = N3.frac (8108989996629328637870765298354137783631077464995306176402350825397) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c2e7290d7ba5307e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-46033747184205225 : Int) * (8108989996629328637870765298354137783631077464995306176402350825397 : Int) * (((77 * 2 ^ 288 : Nat) : Int) : Int) = (-74657439084816738829490430355748347568065968295151844428786637253930279376038019865 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P06AtanDown ^ 2)) * q11EdgeS000G002082P06AtanH2) = N3.frac (-74657439084816738829490430355748347568065968295151844428786637253930279376038019865) (((77 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 288 : Nat) : Int) + (-74657439084816738829490430355748347568065968295151844428786637253930279376038019865 : Int) * 3) * (((231 * 2 ^ 288 : Nat) : Int) : Int) = (38293665231236316995747944636014137442692419413490888787382439860861519479126941801985717 : Int) * 3 * ((77 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082P06AtanDown ^ 2)) * q11EdgeS000G002082P06AtanH2)) = N3.frac (38293665231236316995747944636014137442692419413490888787382439860861519479126941801985717) (((231 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (38293665231236316995747944636014137442692419413490888787382439860861519479126941801985717 : Int) * ((231 * 2 ^ 288 : Nat) : Int) = (38293665231236316995747944636014137442692419413490888787382439860861519479126941801985717 : Int) * ((231 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082P06AtanDown ^ 2)) * q11EdgeS000G002082P06AtanH2)) = q11EdgeS000G002082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P06AtanDown ^ 2) 1 4 q11EdgeS000G002082P06AtanH2 q11EdgeS000G002082P06AtanH1 q11EdgeS000G002082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f7b971f5b7ab6869 : q11EdgeS000G002082P06AtanH0 = N3.frac (180837191273283821440045409744859111989235414713565659841233038155568985809196397924601725943723127372310069377) (((77 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G002082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P06AtanH0_exact : hsum (-q11EdgeS000G002082P06AtanDown ^ 2) 0 6 = q11EdgeS000G002082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G002082P06AtanDown = N3.frac (214554765) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (214554765 : Int) * (214554765 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46033747184205225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P06AtanDown ^ 2) = (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) := pow_two q11EdgeS000G002082P06AtanDown
  have hBridge8 : (q11EdgeS000G002082P06AtanDown ^ 2) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P06AtanDown ^ 2)) = N3.frac (-46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P06AtanH0 = N3.frac (180837191273283821440045409744859111989235414713565659841233038155568985809196397924601725943723127372310069377) (((77 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_f7b971f5b7ab6869
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P06AtanH1 = N3.frac (38293665231236316995747944636014137442692419413490888787382439860861519479126941801985717) (((231 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_47cff142d836f16e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-46033747184205225 : Int) * (38293665231236316995747944636014137442692419413490888787382439860861519479126941801985717 : Int) * (((77 * 2 ^ 360 : Nat) : Int) : Int) = (-587600301337107444596207919839118692141552374970203228366652411109124628452222103096931904062761148923775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((231 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P06AtanDown ^ 2)) * q11EdgeS000G002082P06AtanH1) = N3.frac (-587600301337107444596207919839118692141552374970203228366652411109124628452222103096931904062761148923775) (((77 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 360 : Nat) : Int) + (-587600301337107444596207919839118692141552374970203228366652411109124628452222103096931904062761148923775 : Int) * 1) * (((77 * 2 ^ 360 : Nat) : Int) : Int) = (180837191273283821440045409744859111989235414713565659841233038155568985809196397924601725943723127372310069377 : Int) * 1 * ((77 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082P06AtanDown ^ 2)) * q11EdgeS000G002082P06AtanH1)) = N3.frac (180837191273283821440045409744859111989235414713565659841233038155568985809196397924601725943723127372310069377) (((77 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (180837191273283821440045409744859111989235414713565659841233038155568985809196397924601725943723127372310069377 : Int) * ((77 * 2 ^ 360 : Nat) : Int) = (180837191273283821440045409744859111989235414713565659841233038155568985809196397924601725943723127372310069377 : Int) * ((77 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082P06AtanDown ^ 2)) * q11EdgeS000G002082P06AtanH1)) = q11EdgeS000G002082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P06AtanDown ^ 2) 0 5 q11EdgeS000G002082P06AtanH1 q11EdgeS000G002082P06AtanH0 q11EdgeS000G002082P06AtanH1_exact hBridge33
theorem q11EdgeS000G002082P06AtanP0_exact : (q11EdgeS000G002082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G002082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G002082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_62248d77341684d5 : q11EdgeS000G002082P06AtanP1 = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G002082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P06AtanP1_exact : (q11EdgeS000G002082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G002082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G002082P06AtanP1 = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_62248d77341684d5
  have hBridge2 : q11EdgeS000G002082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082P06AtanDown = N3.frac (214554765) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (214554765 : Int) * (214554765 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46033747184205225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P06AtanDown ^ 2) = (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) := pow_two q11EdgeS000G002082P06AtanDown
  have hBridge10 : (q11EdgeS000G002082P06AtanDown ^ 2) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (46033747184205225 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46033747184205225 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P06AtanP0 * (q11EdgeS000G002082P06AtanDown ^ 2)) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46033747184205225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (46033747184205225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P06AtanP0 * (q11EdgeS000G002082P06AtanDown ^ 2)) = q11EdgeS000G002082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P06AtanDown ^ 2) 0 q11EdgeS000G002082P06AtanP0 q11EdgeS000G002082P06AtanP1 q11EdgeS000G002082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f3366c26802205f4 : q11EdgeS000G002082P06AtanP2 = N3.frac (2119105879819322481387714917300625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G002082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P06AtanP2_exact : (q11EdgeS000G002082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G002082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G002082P06AtanP2 = N3.frac (2119105879819322481387714917300625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f3366c26802205f4
  have hBridge2 : q11EdgeS000G002082P06AtanP1 = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_62248d77341684d5
  have hBridge3 : q11EdgeS000G002082P06AtanDown = N3.frac (214554765) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (214554765 : Int) * (214554765 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46033747184205225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P06AtanDown ^ 2) = (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) := pow_two q11EdgeS000G002082P06AtanDown
  have hBridge10 : (q11EdgeS000G002082P06AtanDown ^ 2) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46033747184205225 : Int) * (46033747184205225 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (2119105879819322481387714917300625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P06AtanP1 * (q11EdgeS000G002082P06AtanDown ^ 2)) = N3.frac (2119105879819322481387714917300625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2119105879819322481387714917300625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (2119105879819322481387714917300625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P06AtanP1 * (q11EdgeS000G002082P06AtanDown ^ 2)) = q11EdgeS000G002082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P06AtanDown ^ 2) 1 q11EdgeS000G002082P06AtanP1 q11EdgeS000G002082P06AtanP2 q11EdgeS000G002082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8b317be69ac54340 : q11EdgeS000G002082P06AtanP3 = N3.frac (97550384328165472210555534442725232769093020765625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G002082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P06AtanP3_exact : (q11EdgeS000G002082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G002082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G002082P06AtanP3 = N3.frac (97550384328165472210555534442725232769093020765625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_8b317be69ac54340
  have hBridge2 : q11EdgeS000G002082P06AtanP2 = N3.frac (2119105879819322481387714917300625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f3366c26802205f4
  have hBridge3 : q11EdgeS000G002082P06AtanDown = N3.frac (214554765) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (214554765 : Int) * (214554765 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46033747184205225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P06AtanDown ^ 2) = (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) := pow_two q11EdgeS000G002082P06AtanDown
  have hBridge10 : (q11EdgeS000G002082P06AtanDown ^ 2) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2119105879819322481387714917300625 : Int) * (46033747184205225 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (97550384328165472210555534442725232769093020765625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P06AtanP2 * (q11EdgeS000G002082P06AtanDown ^ 2)) = N3.frac (97550384328165472210555534442725232769093020765625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97550384328165472210555534442725232769093020765625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (97550384328165472210555534442725232769093020765625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P06AtanP2 * (q11EdgeS000G002082P06AtanDown ^ 2)) = q11EdgeS000G002082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P06AtanDown ^ 2) 2 q11EdgeS000G002082P06AtanP2 q11EdgeS000G002082P06AtanP3 q11EdgeS000G002082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ea7dbe114b5b5506 : q11EdgeS000G002082P06AtanP4 = N3.frac (4490609729884824815882438847762828952825988652798680482936625390625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G002082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P06AtanP4_exact : (q11EdgeS000G002082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G002082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G002082P06AtanP4 = N3.frac (4490609729884824815882438847762828952825988652798680482936625390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_ea7dbe114b5b5506
  have hBridge2 : q11EdgeS000G002082P06AtanP3 = N3.frac (97550384328165472210555534442725232769093020765625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_8b317be69ac54340
  have hBridge3 : q11EdgeS000G002082P06AtanDown = N3.frac (214554765) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (214554765 : Int) * (214554765 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46033747184205225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P06AtanDown ^ 2) = (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) := pow_two q11EdgeS000G002082P06AtanDown
  have hBridge10 : (q11EdgeS000G002082P06AtanDown ^ 2) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97550384328165472210555534442725232769093020765625 : Int) * (46033747184205225 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (4490609729884824815882438847762828952825988652798680482936625390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P06AtanP3 * (q11EdgeS000G002082P06AtanDown ^ 2)) = N3.frac (4490609729884824815882438847762828952825988652798680482936625390625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4490609729884824815882438847762828952825988652798680482936625390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (4490609729884824815882438847762828952825988652798680482936625390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P06AtanP3 * (q11EdgeS000G002082P06AtanDown ^ 2)) = q11EdgeS000G002082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P06AtanDown ^ 2) 3 q11EdgeS000G002082P06AtanP3 q11EdgeS000G002082P06AtanP4 q11EdgeS000G002082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f1990c6a644a3990 : q11EdgeS000G002082P06AtanP5 = N3.frac (206719593008450140394277150956093805519559150559630924921570248328257162695791015625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G002082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P06AtanP5_exact : (q11EdgeS000G002082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G002082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G002082P06AtanP5 = N3.frac (206719593008450140394277150956093805519559150559630924921570248328257162695791015625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_f1990c6a644a3990
  have hBridge2 : q11EdgeS000G002082P06AtanP4 = N3.frac (4490609729884824815882438847762828952825988652798680482936625390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_ea7dbe114b5b5506
  have hBridge3 : q11EdgeS000G002082P06AtanDown = N3.frac (214554765) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (214554765 : Int) * (214554765 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46033747184205225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P06AtanDown ^ 2) = (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) := pow_two q11EdgeS000G002082P06AtanDown
  have hBridge10 : (q11EdgeS000G002082P06AtanDown ^ 2) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4490609729884824815882438847762828952825988652798680482936625390625 : Int) * (46033747184205225 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (206719593008450140394277150956093805519559150559630924921570248328257162695791015625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P06AtanP4 * (q11EdgeS000G002082P06AtanDown ^ 2)) = N3.frac (206719593008450140394277150956093805519559150559630924921570248328257162695791015625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (206719593008450140394277150956093805519559150559630924921570248328257162695791015625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (206719593008450140394277150956093805519559150559630924921570248328257162695791015625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P06AtanP4 * (q11EdgeS000G002082P06AtanDown ^ 2)) = q11EdgeS000G002082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P06AtanDown ^ 2) 4 q11EdgeS000G002082P06AtanP4 q11EdgeS000G002082P06AtanP5 q11EdgeS000G002082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bda4966980f4186a : q11EdgeS000G002082P06AtanP6 = N3.frac (9516077482572791767054619627603041655780814055233593640861250096406118125088366090394087461181640625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G002082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P06AtanP6_exact : (q11EdgeS000G002082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G002082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G002082P06AtanP6 = N3.frac (9516077482572791767054619627603041655780814055233593640861250096406118125088366090394087461181640625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_bda4966980f4186a
  have hBridge2 : q11EdgeS000G002082P06AtanP5 = N3.frac (206719593008450140394277150956093805519559150559630924921570248328257162695791015625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_f1990c6a644a3990
  have hBridge3 : q11EdgeS000G002082P06AtanDown = N3.frac (214554765) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (214554765 : Int) * (214554765 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46033747184205225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P06AtanDown ^ 2) = (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanDown) := pow_two q11EdgeS000G002082P06AtanDown
  have hBridge10 : (q11EdgeS000G002082P06AtanDown ^ 2) = N3.frac (46033747184205225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (206719593008450140394277150956093805519559150559630924921570248328257162695791015625 : Int) * (46033747184205225 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (9516077482572791767054619627603041655780814055233593640861250096406118125088366090394087461181640625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P06AtanP5 * (q11EdgeS000G002082P06AtanDown ^ 2)) = N3.frac (9516077482572791767054619627603041655780814055233593640861250096406118125088366090394087461181640625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9516077482572791767054619627603041655780814055233593640861250096406118125088366090394087461181640625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (9516077482572791767054619627603041655780814055233593640861250096406118125088366090394087461181640625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P06AtanP5 * (q11EdgeS000G002082P06AtanDown ^ 2)) = q11EdgeS000G002082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P06AtanDown ^ 2) 5 q11EdgeS000G002082P06AtanP5 q11EdgeS000G002082P06AtanP6 q11EdgeS000G002082P06AtanP5_exact hBridge19
def q11EdgeS000G002082P06AtanSeries : QI := ⟨((2381929796873705812958611047066602472605639094337324752202840337586888177231424134615849726257855842311386519192089277752845009202455460531815 : Rat) / (1001 * 2 ^ 468)), ((2381929797567566403912344965676415047031717051449971178468718608273124846851707035362580492330063696309856597159538233013600237175754388058521 : Rat) / (1001 * 2 ^ 468))⟩
def q11EdgeS000G002082P06AtanShifted : QI := ⟨((2381929796873705812958611047066602472605639094337324752202840337586888177231424134615849726257855842311386519192089277752845009202455460531815 : Rat) / (1001 * 2 ^ 468)), ((2381929797567566403912344965676415047031717051449971178468718608273124846851707035362580492330063696309856597159538233013600237175754388058521 : Rat) / (1001 * 2 ^ 468))⟩
def q11EdgeS000G002082P06AtanPositive : QI := ⟨((114058572862270078783517161643252414322163608616061413156459392347997147866631040251437749794497259558327517083583044815036985146136896195978950377811685415863 : Rat) / (95462799072265625 * 2 ^ 468)), ((114058572862336250486356848309517482279107467716576626884462986699481797821199978588340597186297858039501141030199178681784895936376386591268356206485889082441 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS000G002082P06AtanValue : QI := ⟨((430918990273 : Rat) / 274877906944), ((861837980547 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1611becd45da77aa : q11EdgeS000G002082P06AtanSeries.lo = N3.frac (2381929796873705812958611047066602472605639094337324752202840337586888177231424134615849726257855842311386519192089277752845009202455460531815) (((1001 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G002082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7935f0c4854538c : q11EdgeS000G002082P06AtanSeries.hi = N3.frac (2381929797567566403912344965676415047031717051449971178468718608273124846851707035362580492330063696309856597159538233013600237175754388058521) (((1001 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G002082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P06AtanSeries_exact : atser q11EdgeS000G002082P06AtanRatio = q11EdgeS000G002082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G002082P06AtanRatio q11EdgeS000G002082P06AtanDown q11EdgeS000G002082P06AtanUp q11EdgeS000G002082P06AtanH0 q11EdgeS000G002082P06AtanP6 q11EdgeS000G002082P06AtanSeries
    q11EdgeS000G002082P06AtanDown_exact q11EdgeS000G002082P06AtanUp_exact q11EdgeS000G002082P06AtanH0_exact q11EdgeS000G002082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P06AtanDown = N3.frac (214554765) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G002082P06AtanUp = N3.frac (3432876241) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082P06AtanH0 = N3.frac (180837191273283821440045409744859111989235414713565659841233038155568985809196397924601725943723127372310069377) (((77 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_f7b971f5b7ab6869
  have hBridge7 : q11EdgeS000G002082P06AtanP6 = N3.frac (9516077482572791767054619627603041655780814055233593640861250096406118125088366090394087461181640625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_bda4966980f4186a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (214554765 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214554765 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G002082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (214554765 : Int) * (180837191273283821440045409744859111989235414713565659841233038155568985809196397924601725943723127372310069377 : Int) * (((77 * 2 ^ 396 : Nat) : Int) : Int) = (38799481076899461087370904477136956730959086933546622459305691811704137191580467995559411028449918818431054442315931405 : Int) * 68719476736 * ((77 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanH0) = N3.frac (38799481076899461087370904477136956730959086933546622459305691811704137191580467995559411028449918818431054442315931405) (((77 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (214554765 : Int) * (9516077482572791767054619627603041655780814055233593640861250096406118125088366090394087461181640625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2041719767995196932974338656364758115741263451129340703720479912040642018890574990758472192623273526611328125 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanP6) = N3.frac (2041719767995196932974338656364758115741263451129340703720479912040642018890574990758472192623273526611328125) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2041719767995196932974338656364758115741263451129340703720479912040642018890574990758472192623273526611328125 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (2041719767995196932974338656364758115741263451129340703720479912040642018890574990758472192623273526611328125 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanP6) / (13 : Rat)) = N3.frac (2041719767995196932974338656364758115741263451129340703720479912040642018890574990758472192623273526611328125) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((38799481076899461087370904477136956730959086933546622459305691811704137191580467995559411028449918818431054442315931405 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (2041719767995196932974338656364758115741263451129340703720479912040642018890574990758472192623273526611328125 : Int) * ((77 * 2 ^ 396 : Nat) : Int)) * (((1001 * 2 ^ 468 : Nat) : Int) : Int) = (2381929796873705812958611047066602472605639094337324752202840337586888177231424134615849726257855842311386519192089277752845009202455460531815 : Int) * ((77 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanH0) - ((q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanP6) / (13 : Rat))) = N3.frac (2381929796873705812958611047066602472605639094337324752202840337586888177231424134615849726257855842311386519192089277752845009202455460531815) (((1001 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((38799481076899461087370904477136956730959086933546622459305691811704137191580467995559411028449918818431054442315931405 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (2041719767995196932974338656364758115741263451129340703720479912040642018890574990758472192623273526611328125 : Int) * ((77 * 2 ^ 396 : Nat) : Int)) * (((1001 * 2 ^ 468 : Nat) : Int) : Int) = (2381929796873705812958611047066916897449910354665002800355920510336712331802898053084222680164310101182295667740666082470508993325553605063065 : Int) * ((77 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanH0) + ((q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanP6) / (13 : Rat))) = N3.frac (2381929796873705812958611047066916897449910354665002800355920510336712331802898053084222680164310101182295667740666082470508993325553605063065) (((1001 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3432876241 : Int) * 68719476736 - (214554765 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G002082P06AtanUp - q11EdgeS000G002082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((2381929796873705812958611047066916897449910354665002800355920510336712331802898053084222680164310101182295667740666082470508993325553605063065 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 468 : Nat) : Int)) * (((1001 * 2 ^ 468 : Nat) : Int) : Int) = (2381929797567566403912344965676415047031717051449971178468718608273124846851707035362580492330063696309856597159538233013600237175754388058521 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanH0) + ((q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G002082P06AtanUp - q11EdgeS000G002082P06AtanDown)) = N3.frac (2381929797567566403912344965676415047031717051449971178468718608273124846851707035362580492330063696309856597159538233013600237175754388058521) (((1001 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G002082P06AtanSeries.lo = N3.frac (2381929796873705812958611047066602472605639094337324752202840337586888177231424134615849726257855842311386519192089277752845009202455460531815) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1611becd45da77aa
  have hBridge52 : q11EdgeS000G002082P06AtanSeries.hi = N3.frac (2381929797567566403912344965676415047031717051449971178468718608273124846851707035362580492330063696309856597159538233013600237175754388058521) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a7935f0c4854538c
  have hInt53 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (2381929796873705812958611047066602472605639094337324752202840337586888177231424134615849726257855842311386519192089277752845009202455460531815 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) = (2381929796873705812958611047066602472605639094337324752202840337586888177231424134615849726257855842311386519192089277752845009202455460531815 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanH0) - ((q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanP6) / (13 : Rat))) = q11EdgeS000G002082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (2381929797567566403912344965676415047031717051449971178468718608273124846851707035362580492330063696309856597159538233013600237175754388058521 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) = (2381929797567566403912344965676415047031717051449971178468718608273124846851707035362580492330063696309856597159538233013600237175754388058521 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanH0) + ((q11EdgeS000G002082P06AtanDown * q11EdgeS000G002082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G002082P06AtanUp - q11EdgeS000G002082P06AtanDown)) = q11EdgeS000G002082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4425fc46f16c47a5 : q11EdgeS000G002082P06AtanShifted.lo = N3.frac (2381929796873705812958611047066602472605639094337324752202840337586888177231424134615849726257855842311386519192089277752845009202455460531815) (((1001 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G002082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f1ac5080737f54ca : q11EdgeS000G002082P06AtanShifted.hi = N3.frac (2381929797567566403912344965676415047031717051449971178468718608273124846851707035362580492330063696309856597159538233013600237175754388058521) (((1001 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G002082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P06AtanShifted_exact : atanS q11EdgeS000G002082P06AtanReduced = q11EdgeS000G002082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G002082P06AtanReduced q11EdgeS000G002082P06AtanRatio q11EdgeS000G002082P06AtanIndex q11EdgeS000G002082P06AtanSeries q11EdgeS000G002082P06AtanShifted
    q11EdgeS000G002082P06AtanIndex_exact q11EdgeS000G002082P06AtanRatio_exact q11EdgeS000G002082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P06AtanSeries.lo = N3.frac (2381929796873705812958611047066602472605639094337324752202840337586888177231424134615849726257855842311386519192089277752845009202455460531815) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1611becd45da77aa
  have hBridge5 : q11EdgeS000G002082P06AtanSeries.hi = N3.frac (2381929797567566403912344965676415047031717051449971178468718608273124846851707035362580492330063696309856597159538233013600237175754388058521) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a7935f0c4854538c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) + (2381929796873705812958611047066602472605639094337324752202840337586888177231424134615849726257855842311386519192089277752845009202455460531815 : Int) * 1) * (((1001 * 2 ^ 468 : Nat) : Int) : Int) = (2381929796873705812958611047066602472605639094337324752202840337586888177231424134615849726257855842311386519192089277752845009202455460531815 : Int) * 1 * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G002082P06AtanSeries.lo) = N3.frac (2381929796873705812958611047066602472605639094337324752202840337586888177231424134615849726257855842311386519192089277752845009202455460531815) (((1001 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) + (2381929797567566403912344965676415047031717051449971178468718608273124846851707035362580492330063696309856597159538233013600237175754388058521 : Int) * 1) * (((1001 * 2 ^ 468 : Nat) : Int) : Int) = (2381929797567566403912344965676415047031717051449971178468718608273124846851707035362580492330063696309856597159538233013600237175754388058521 : Int) * 1 * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G002082P06AtanSeries.hi) = N3.frac (2381929797567566403912344965676415047031717051449971178468718608273124846851707035362580492330063696309856597159538233013600237175754388058521) (((1001 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G002082P06AtanShifted.lo = N3.frac (2381929796873705812958611047066602472605639094337324752202840337586888177231424134615849726257855842311386519192089277752845009202455460531815) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4425fc46f16c47a5
  have hBridge17 : q11EdgeS000G002082P06AtanShifted.hi = N3.frac (2381929797567566403912344965676415047031717051449971178468718608273124846851707035362580492330063696309856597159538233013600237175754388058521) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f1ac5080737f54ca
  have hInt18 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (2381929796873705812958611047066602472605639094337324752202840337586888177231424134615849726257855842311386519192089277752845009202455460531815 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) = (2381929796873705812958611047066602472605639094337324752202840337586888177231424134615849726257855842311386519192089277752845009202455460531815 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G002082P06AtanSeries.lo) = q11EdgeS000G002082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (2381929797567566403912344965676415047031717051449971178468718608273124846851707035362580492330063696309856597159538233013600237175754388058521 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) = (2381929797567566403912344965676415047031717051449971178468718608273124846851707035362580492330063696309856597159538233013600237175754388058521 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G002082P06AtanSeries.hi) = q11EdgeS000G002082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G002082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d68843eb769527e0 : q11EdgeS000G002082P06AtanPositive.lo = N3.frac (114058572862270078783517161643252414322163608616061413156459392347997147866631040251437749794497259558327517083583044815036985146136896195978950377811685415863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G002082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d173d00a0cc3489c : q11EdgeS000G002082P06AtanPositive.hi = N3.frac (114058572862336250486356848309517482279107467716576626884462986699481797821199978588340597186297858039501141030199178681784895936376386591268356206485889082441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G002082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P06AtanPositive_exact : atanP q11EdgeS000G002082P06AtanMagnitude = q11EdgeS000G002082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G002082P06AtanMagnitude q11EdgeS000G002082P06AtanReduced q11EdgeS000G002082P06AtanShifted q11EdgeS000G002082P06AtanPositive
    q11EdgeS000G002082P06AtanReduced_exact q11EdgeS000G002082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P06AtanMagnitude = N3.frac (1757994713793116334129) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (1 : Int) * 5488780775000000000 < (1757994713793116334129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1752505933018116334128 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G002082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G002082P06AtanShifted.lo = N3.frac (2381929796873705812958611047066602472605639094337324752202840337586888177231424134615849726257855842311386519192089277752845009202455460531815) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4425fc46f16c47a5
  have hBridge24 : q11EdgeS000G002082P06AtanShifted.hi = N3.frac (2381929797567566403912344965676415047031717051449971178468718608273124846851707035362580492330063696309856597159538233013600237175754388058521) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f1ac5080737f54ca
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) - (2381929797567566403912344965676415047031717051449971178468718608273124846851707035362580492330063696309856597159538233013600237175754388058521 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (114058572862270078783517161643252414322163608616061413156459392347997147866631040251437749794497259558327517083583044815036985146136896195978950377811685415863 : Int) * 100000000000000000000 * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082P06AtanShifted.hi) = N3.frac (114058572862270078783517161643252414322163608616061413156459392347997147866631040251437749794497259558327517083583044815036985146136896195978950377811685415863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) - (2381929796873705812958611047066602472605639094337324752202840337586888177231424134615849726257855842311386519192089277752845009202455460531815 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (114058572862336250486356848309517482279107467716576626884462986699481797821199978588340597186297858039501141030199178681784895936376386591268356206485889082441 : Int) * 200000000000000000000 * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082P06AtanShifted.lo) = N3.frac (114058572862336250486356848309517482279107467716576626884462986699481797821199978588340597186297858039501141030199178681784895936376386591268356206485889082441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G002082P06AtanPositive.lo = N3.frac (114058572862270078783517161643252414322163608616061413156459392347997147866631040251437749794497259558327517083583044815036985146136896195978950377811685415863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d68843eb769527e0
  have hBridge46 : q11EdgeS000G002082P06AtanPositive.hi = N3.frac (114058572862336250486356848309517482279107467716576626884462986699481797821199978588340597186297858039501141030199178681784895936376386591268356206485889082441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d173d00a0cc3489c
  have hInt47 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (114058572862270078783517161643252414322163608616061413156459392347997147866631040251437749794497259558327517083583044815036985146136896195978950377811685415863 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (114058572862270078783517161643252414322163608616061413156459392347997147866631040251437749794497259558327517083583044815036985146136896195978950377811685415863 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082P06AtanShifted.hi) = q11EdgeS000G002082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (114058572862336250486356848309517482279107467716576626884462986699481797821199978588340597186297858039501141030199178681784895936376386591268356206485889082441 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (114058572862336250486356848309517482279107467716576626884462986699481797821199978588340597186297858039501141030199178681784895936376386591268356206485889082441 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082P06AtanShifted.lo) = q11EdgeS000G002082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G002082P06AtanValue_exact : atanI q11EdgeS000G002082P06AtanArgument = q11EdgeS000G002082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G002082P06AtanArgument q11EdgeS000G002082P06AtanMagnitude q11EdgeS000G002082P06AtanPositive q11EdgeS000G002082P06AtanValue
    q11EdgeS000G002082P06AtanMagnitude_exact q11EdgeS000G002082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P06AtanArgument = N3.frac (1757994713793116334129) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (0 : Int) * 5488780775000000000 ≤ (1757994713793116334129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757994713793116334129 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G002082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082P06AtanPositive.lo = N3.frac (114058572862270078783517161643252414322163608616061413156459392347997147866631040251437749794497259558327517083583044815036985146136896195978950377811685415863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d68843eb769527e0
  have hBridge10 : q11EdgeS000G002082P06AtanPositive.hi = N3.frac (114058572862336250486356848309517482279107467716576626884462986699481797821199978588340597186297858039501141030199178681784895936376386591268356206485889082441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d173d00a0cc3489c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1723675961092 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) ≤ (114058572862270078783517161643252414322163608616061413156459392347997147866631040251437749794497259558327517083583044815036985146136896195978950377811685415863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24820657924277340957227094552407974037045114157688855210422424875491537258457196941253125861813980162009438153882810092656440078529904104456424389566621810688 rfl
  have hInt13 : (114058572862270078783517161643252414322163608616061413156459392347997147866631040251437749794497259558327517083583044815036985146136896195978950377811685415863 : Int) * 1099511627776 < ((1723675961092 : Int)+1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 47935898377712908786760218617181279851754386047111682623754744062490455481693935183698598314633752750622890258904434318490373544494422961143575610433378189311 rfl
  have hBridge14 : (rdn q11EdgeS000G002082P06AtanPositive.lo) = N3.frac (1723675961092) 1099511627776 := root129_rdn_cert (1723675961092 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1723675961094 : Int)-1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) < (114058572862336250486356848309517482279107467716576626884462986699481797821199978588340597186297858039501141030199178681784895936376386591268356206485889082441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24820658324260739212147517009419922002919460282661657555931809763167383734526090944293473331570803670175784593012038104966203856877862332292273809290969481215 rfl
  have hInt17 : (114058572862336250486356848309517482279107467716576626884462986699481797821199978588340597186297858039501141030199178681784895936376386591268356206485889082441 : Int) * 1099511627776 ≤ (1723675961094 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47935897977729510531839796160169331885880039922138880278245359174814609005625041180658250844876929242456543819775206306180609766146464733307726190709030518784 rfl
  have hBridge18 : (rup q11EdgeS000G002082P06AtanPositive.hi) = N3.frac (1723675961094) 1099511627776 := root129_rup_cert (1723675961094 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G002082P06AtanValue.lo = N3.frac (430918990273) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G002082P06AtanValue.hi = N3.frac (861837980547) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723675961092 : Int) * 274877906944 = (430918990273 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G002082P06AtanPositive.lo) = q11EdgeS000G002082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723675961094 : Int) * 549755813888 = (861837980547 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G002082P06AtanPositive.hi) = q11EdgeS000G002082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G002082P06 : EV := ⟨⟨((-1011422626983 : Rat) / 1099511627776), ((-252855656745 : Rat) / 274877906944)⟩, ⟨((374968031819 : Rat) / 1099511627776), ((93742007955 : Rat) / 274877906944)⟩, ⟨((430918990273 : Rat) / 274877906944), ((861837980547 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G002082P06AtU_exact : edge q11EdgeS000G002082P06U q11EdgeS000G002082Y = q11EdgeS000G002082P06 := by
  refine q11Edge082_exact q11EdgeS000G002082P06U q11EdgeS000G002082Y q11EdgeS000G002082P06LogArgument q11EdgeS000G002082P06AtanArgument q11EdgeS000G002082P06LogValue q11EdgeS000G002082P06AtanValue q11EdgeS000G002082P06
    q11EdgeS000G002082P06LogArgument_exact q11EdgeS000G002082P06AtanArgument_exact q11EdgeS000G002082P06LogValue_exact q11EdgeS000G002082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P06U = N3.frac (1757994713793116334129) (1250004595902350605000) := rfl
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
  have hInt17 : 0 < (1250004595902350605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250004595902350604999 rfl
  have hInt18 : (0 : Int) * 1250004595902350605000 ≤ (1757994713793116334129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757994713793116334129 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G002082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000919180470121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000919180470120 rfl
  have hInt22 : (0 : Int) * 250000919180470121 ≤ (1097756155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097756155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G002082P06LogValue.lo = N3.frac (374968031819) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G002082P06LogValue.hi = N3.frac (93742007955) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (374968031819 : Int) * (1099511627776 : Int) = (374968031819 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P06LogValue.lo) = N3.frac (374968031819) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (93742007955 : Int) * (274877906944 : Int) = (93742007955 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P06LogValue.hi) = N3.frac (93742007955) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G002082P06AtanValue.lo = N3.frac (430918990273) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G002082P06AtanValue.hi = N3.frac (861837980547) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((374968031819 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-724543595957 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P06LogValue.lo) - (1 : Rat)) = N3.frac (-724543595957) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374394587968074613248208404480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1757994713793116334129 : Int) * (-724543595957 : Int) * (1374394587968074613248208404480000 : Int) = (-1273743811605061536083059185516453 : Int) * 1250004595902350605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1273743811605061536083059185516453) (1374394587968074613248208404480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073745771850058291600162816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1097756155000000 : Int) * (430918990273 : Int) * (1073745771850058291600162816 : Int) = (7391312091852670004921875 : Int) * 250000919180470121 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G002082Y * q11EdgeS000G002082P06AtanValue.lo) = N3.frac (7391312091852670004921875) (1073745771850058291600162816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374394587968074613248208404480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073745771850058291600162816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374394587968074613248208404480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1273743811605061536083059185516453 : Int) * 1073745771850058291600162816 + (7391312091852670004921875 : Int) * 1374394587968074613248208404480000) * (1374394587968074613248208404480000 : Int) = (-1264282932127490118476759185516453 : Int) * 1374394587968074613248208404480000 * 1073745771850058291600162816 := rfl
  have hBridge57 : ((q11EdgeS000G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P06AtanValue.lo)) = N3.frac (-1264282932127490118476759185516453) (1374394587968074613248208404480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((93742007955 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-181135898989 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P06LogValue.hi) - (1 : Rat)) = N3.frac (-181135898989) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343598646992018653312052101120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1757994713793116334129 : Int) * (-181135898989 : Int) * (343598646992018653312052101120000 : Int) = (-318435952900825885342316517295581 : Int) * 1250004595902350605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P06LogValue.hi) - (1 : Rat))) = N3.frac (-318435952900825885342316517295581) (343598646992018653312052101120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147491543700116583200325632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1097756155000000 : Int) * (861837980547 : Int) * (2147491543700116583200325632 : Int) = (14782624183722492449765625 : Int) * 250000919180470121 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G002082Y * q11EdgeS000G002082P06AtanValue.hi) = N3.frac (14782624183722492449765625) (2147491543700116583200325632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343598646992018653312052101120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147491543700116583200325632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343598646992018653312052101120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-318435952900825885342316517295581 : Int) * 2147491543700116583200325632 + (14782624183722492449765625 : Int) * 343598646992018653312052101120000) * (343598646992018653312052101120000 : Int) = (-316070733031430286550354017295581 : Int) * 343598646992018653312052101120000 * 2147491543700116583200325632 := rfl
  have hBridge77 : ((q11EdgeS000G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P06AtanValue.hi)) = N3.frac (-316070733031430286550354017295581) (343598646992018653312052101120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374394587968074613248208404480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1011422626983 : Int) * 1374394587968074613248208404480000 ≤ (-1264282932127490118476759185516453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 977122544318093385065424824041472 rfl
  have hInt80 : (-1264282932127490118476759185516453 : Int) * 1099511627776 < ((-1011422626983 : Int)+1) * 1374394587968074613248208404480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397272043649981228182783580438527 rfl
  have hBridge81 : (rdn ((q11EdgeS000G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P06AtanValue.lo))) = N3.frac (-1011422626983) 1099511627776 := root129_rdn_cert (-1011422626983 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343598646992018653312052101120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1011422626980 : Int)-1) * 343598646992018653312052101120000 < (-316070733031430286550354017295581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43334738583767117005929677062143 rfl
  have hInt84 : (-316070733031430286550354017295581 : Int) * 1099511627776 ≤ (-1011422626980 : Int) * 343598646992018653312052101120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300263908408251536306122424057856 rfl
  have hBridge85 : (rup ((q11EdgeS000G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P06AtanValue.hi))) = N3.frac (-1011422626980) 1099511627776 := root129_rup_cert (-1011422626980 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G002082P06.g.lo = N3.frac (-1011422626983) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1011422626983 : Int) * 1099511627776 = (-1011422626983 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P06AtanValue.lo))) = q11EdgeS000G002082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G002082P06.g.hi = N3.frac (-252855656745) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1011422626980 : Int) * 274877906944 = (-252855656745 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P06AtanValue.hi))) = q11EdgeS000G002082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G002082P06.l.lo = N3.frac (374968031819) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (374968031819 : Int) * 1099511627776 = (374968031819 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P06LogValue.lo) = q11EdgeS000G002082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G002082P06.l.hi = N3.frac (93742007955) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (93742007955 : Int) * 274877906944 = (93742007955 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P06LogValue.hi) = q11EdgeS000G002082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G002082P06.a.lo = N3.frac (430918990273) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (430918990273 : Int) * 274877906944 = (430918990273 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G002082P06AtanValue.lo = q11EdgeS000G002082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G002082P06.a.hi = N3.frac (861837980547) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (861837980547 : Int) * 549755813888 = (861837980547 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G002082P06AtanValue.hi = q11EdgeS000G002082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G002082P06_exact : edge (q11EdgeS000G002082X - pinnedEdge 6) q11EdgeS000G002082Y = q11EdgeS000G002082P06 := by
  rw [q11EdgeS000G002082P06U_exact]
  exact q11EdgeS000G002082P06AtU_exact

end Li2Lean.P0.Q11Data
end
