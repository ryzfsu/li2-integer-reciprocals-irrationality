/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G002.Coordinates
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
def q11EdgeS002G002082P07U : Rat := ((31907012839914024443 : Rat) / 25100366342601925625)
def q11EdgeS002G002082P07LogArgument : Rat := ((1031215746797407373449319588036401460249 : Rat) / 630028390532823568360636941958031640625)
def q11EdgeS002G002082P07AtanArgument : Rat := ((31907012839914024443 : Rat) / 3627434138750000000)
theorem q11EdgeS002G002082P07U_exact : q11EdgeS002G002082X - pinnedEdge 7 = q11EdgeS002G002082P07U := by
  have hBridge1 : q11EdgeS002G002082X = N3.frac (481159399802729526169) (200802930740815405000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25100366342601925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481159399802729526169 : Int) * 32 - (36 : Int) * 200802930740815405000) * (25100366342601925625 : Int) = (31907012839914024443 : Int) * 200802930740815405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G002082X - pinnedEdge 7) = N3.frac (31907012839914024443) (25100366342601925625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G002082P07U = N3.frac (31907012839914024443) (25100366342601925625) := rfl
  have hInt9 : (25100366342601925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25100366342601925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31907012839914024443 : Int) * 25100366342601925625 = (31907012839914024443 : Int) * 25100366342601925625 := rfl
  have hBridge12 : (q11EdgeS002G002082X - pinnedEdge 7) = q11EdgeS002G002082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G002082P07LogArgument_exact : q11EdgeS002G002082P07U ^ 2 + q11EdgeS002G002082Y ^ 2 = q11EdgeS002G002082P07LogArgument := by
  have hBridge1 : q11EdgeS002G002082P07U = N3.frac (31907012839914024443) (25100366342601925625) := rfl
  have hInt2 : (25100366342601925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25100366342601925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (630028390532823568360636941958031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31907012839914024443 : Int) * (31907012839914024443 : Int) * (630028390532823568360636941958031640625 : Int) = (1018057468366438419197757088036401460249 : Int) * 25100366342601925625 * 25100366342601925625 := rfl
  have hBridge6 : (q11EdgeS002G002082P07U * q11EdgeS002G002082P07U) = N3.frac (1018057468366438419197757088036401460249) (630028390532823568360636941958031640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P07U ^ 2) = (q11EdgeS002G002082P07U * q11EdgeS002G002082P07U) := pow_two q11EdgeS002G002082P07U
  have hBridge8 : (q11EdgeS002G002082P07U ^ 2) = N3.frac (1018057468366438419197757088036401460249) (630028390532823568360636941958031640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt10 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1612872679764028335003230571412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5803894622000000 : Int) * (5803894622000000 : Int) * (1612872679764028335003230571412561 : Int) = (33685192783280522884000000000000 : Int) * 40160586148163081 * 40160586148163081 := rfl
  have hBridge14 : (q11EdgeS002G002082Y * q11EdgeS002G002082Y) = N3.frac (33685192783280522884000000000000) (1612872679764028335003230571412561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G002082Y ^ 2) = (q11EdgeS002G002082Y * q11EdgeS002G002082Y) := pow_two q11EdgeS002G002082Y
  have hBridge16 : (q11EdgeS002G002082Y ^ 2) = N3.frac (33685192783280522884000000000000) (1612872679764028335003230571412561) := hBridge15.trans hBridge14
  have hInt17 : (630028390532823568360636941958031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1612872679764028335003230571412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (630028390532823568360636941958031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1018057468366438419197757088036401460249 : Int) * 1612872679764028335003230571412561 + (33685192783280522884000000000000 : Int) * 630028390532823568360636941958031640625) * (630028390532823568360636941958031640625 : Int) = (1031215746797407373449319588036401460249 : Int) * 630028390532823568360636941958031640625 * 1612872679764028335003230571412561 := rfl
  have hBridge21 : ((q11EdgeS002G002082P07U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = N3.frac (1031215746797407373449319588036401460249) (630028390532823568360636941958031640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G002082P07LogArgument = N3.frac (1031215746797407373449319588036401460249) (630028390532823568360636941958031640625) := rfl
  have hInt23 : (630028390532823568360636941958031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (630028390532823568360636941958031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1031215746797407373449319588036401460249 : Int) * 630028390532823568360636941958031640625 = (1031215746797407373449319588036401460249 : Int) * 630028390532823568360636941958031640625 := rfl
  have hBridge26 : ((q11EdgeS002G002082P07U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = q11EdgeS002G002082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G002082P07AtanArgument_exact : q11EdgeS002G002082P07U / q11EdgeS002G002082Y = q11EdgeS002G002082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G002082P07U = N3.frac (31907012839914024443) (25100366342601925625) := rfl
  have hBridge2 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt3 : (25100366342601925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3627434138750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5803894622000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31907012839914024443 : Int) * 40160586148163081 * (3627434138750000000 : Int) = (31907012839914024443 : Int) * 25100366342601925625 * (5803894622000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G002082P07U / q11EdgeS002G002082Y) = N3.frac (31907012839914024443) (3627434138750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G002082P07AtanArgument = N3.frac (31907012839914024443) (3627434138750000000) := rfl
  have hInt10 : (3627434138750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3627434138750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31907012839914024443 : Int) * 3627434138750000000 = (31907012839914024443 : Int) * 3627434138750000000 := rfl
  have hBridge13 : (q11EdgeS002G002082P07U / q11EdgeS002G002082Y) = q11EdgeS002G002082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G002082P07LogK : Int := 1
def q11EdgeS002G002082P07LogDown : Rat := ((899827469195 : Rat) / 1099511627776)
def q11EdgeS002G002082P07LogUp : Rat := ((224956867299 : Rat) / 274877906944)
def q11EdgeS002G002082P07LogY : Rat := ((-199684158581 : Rat) / 1999339096971)
theorem q11EdgeS002G002082P07LogK_exact : logRed q11EdgeS002G002082P07LogArgument = q11EdgeS002G002082P07LogK := by
  have hBridge1 : q11EdgeS002G002082P07LogArgument = N3.frac (1031215746797407373449319588036401460249) (630028390532823568360636941958031640625) := rfl
  have hInt2 : (630028390532823568360636941958031640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-63884674523375744821842957479701835251 : Int) * 1031215746797407373449319588036401460249 + (104564942370005830897717599438972399996 : Int) * 630028390532823568360636941958031640625 = 1 := rfl
  have hBridge4 : q11EdgeS002G002082P07LogArgument.num = (1031215746797407373449319588036401460249 : Int) ∧ q11EdgeS002G002082P07LogArgument.den = (630028390532823568360636941958031640625 : Nat) := N3.canonical hInt2 (-63884674523375744821842957479701835251) (104564942370005830897717599438972399996) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1031215746797407373449319588036401460249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1031215746797407373449319588036401460249 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1031215746797407373449319588036401460249 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 630028390532823568360636941958031640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (630028390532823568360636941958031640625 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 630028390532823568360636941958031640625 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (630028390532823568360636941958031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1260056781065647136721273883916063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1031215746797407373449319588036401460249 : Int) * 1 * (1260056781065647136721273883916063281250 : Int) = (1031215746797407373449319588036401460249 : Int) * 630028390532823568360636941958031640625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G002082P07LogArgument / pow2z (1 : Int)) = N3.frac (1031215746797407373449319588036401460249) (1260056781065647136721273883916063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1260056781065647136721273883916063281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260056781065647136721273883916063281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1031215746797407373449319588036401460249 : Int) * 3 ≤ (4 : Int) * 1260056781065647136721273883916063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1946579883870366426537136771555048744253 rfl
  have hBridge42 : (q11EdgeS002G002082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1260056781065647136721273883916063281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260056781065647136721273883916063281249 rfl
  have hInt45 : (2 : Int) * 1260056781065647136721273883916063281250 ≤ (1031215746797407373449319588036401460249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 573533678260927846905410996277077818247 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G002082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G002082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G002082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1031215746797407373449319588036401460249 : Int) - (Nat.log2 630028390532823568360636941958031640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G002082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G002082P07LogDown_exact : rdn (q11EdgeS002G002082P07LogArgument / pow2z q11EdgeS002G002082P07LogK) = q11EdgeS002G002082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G002082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G002082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P07LogArgument = N3.frac (1031215746797407373449319588036401460249) (630028390532823568360636941958031640625) := rfl
  have hInt10 : (630028390532823568360636941958031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1260056781065647136721273883916063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1031215746797407373449319588036401460249 : Int) * 1 * (1260056781065647136721273883916063281250 : Int) = (1031215746797407373449319588036401460249 : Int) * 630028390532823568360636941958031640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P07LogArgument / pow2z q11EdgeS002G002082P07LogK) = N3.frac (1031215746797407373449319588036401460249) (1260056781065647136721273883916063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1260056781065647136721273883916063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (899827469195 : Int) * 1260056781065647136721273883916063281250 ≤ (1031215746797407373449319588036401460249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1161381887044075000906066925146352182474 rfl
  have hInt18 : (1031215746797407373449319588036401460249 : Int) * 1099511627776 < ((899827469195 : Int)+1) * 1260056781065647136721273883916063281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98674894021572135815206958769711098775 rfl
  have hBridge19 : (rdn (q11EdgeS002G002082P07LogArgument / pow2z q11EdgeS002G002082P07LogK)) = N3.frac (899827469195) 1099511627776 := root129_rdn_cert (899827469195 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082P07LogDown = N3.frac (899827469195) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899827469195 : Int) * 1099511627776 = (899827469195 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G002082P07LogArgument / pow2z q11EdgeS002G002082P07LogK)) = q11EdgeS002G002082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082P07LogUp_exact : rup (q11EdgeS002G002082P07LogArgument / pow2z q11EdgeS002G002082P07LogK) = q11EdgeS002G002082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G002082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G002082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P07LogArgument = N3.frac (1031215746797407373449319588036401460249) (630028390532823568360636941958031640625) := rfl
  have hInt10 : (630028390532823568360636941958031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1260056781065647136721273883916063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1031215746797407373449319588036401460249 : Int) * 1 * (1260056781065647136721273883916063281250 : Int) = (1031215746797407373449319588036401460249 : Int) * 630028390532823568360636941958031640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P07LogArgument / pow2z q11EdgeS002G002082P07LogK) = N3.frac (1031215746797407373449319588036401460249) (1260056781065647136721273883916063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1260056781065647136721273883916063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((899827469196 : Int)-1) * 1260056781065647136721273883916063281250 < (1031215746797407373449319588036401460249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1161381887044075000906066925146352182473 rfl
  have hInt18 : (1031215746797407373449319588036401460249 : Int) * 1099511627776 ≤ (899827469196 : Int) * 1260056781065647136721273883916063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98674894021572135815206958769711098776 rfl
  have hBridge19 : (rup (q11EdgeS002G002082P07LogArgument / pow2z q11EdgeS002G002082P07LogK)) = N3.frac (899827469196) 1099511627776 := root129_rup_cert (899827469196 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082P07LogUp = N3.frac (224956867299) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899827469196 : Int) * 274877906944 = (224956867299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G002082P07LogArgument / pow2z q11EdgeS002G002082P07LogK)) = q11EdgeS002G002082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082P07LogY_exact : logCoordinate q11EdgeS002G002082P07LogDown = q11EdgeS002G002082P07LogY := by
  have hBridge1 : q11EdgeS002G002082P07LogDown = N3.frac (899827469195) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((899827469195 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-199684158581 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G002082P07LogDown - (1 : Rat)) = N3.frac (-199684158581) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((899827469195 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1999339096971 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G002082P07LogDown + (1 : Rat)) = N3.frac (1999339096971) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-199684158581 : Int) * 1099511627776 * (1999339096971 : Int) = (-199684158581 : Int) * 1099511627776 * (1999339096971 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G002082P07LogDown - (1 : Rat)) / (q11EdgeS002G002082P07LogDown + (1 : Rat))) = N3.frac (-199684158581) (1999339096971) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G002082P07LogDown = ((q11EdgeS002G002082P07LogDown - (1 : Rat)) / (q11EdgeS002G002082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G002082P07LogDown = N3.frac (-199684158581) (1999339096971) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G002082P07LogY = N3.frac (-199684158581) (1999339096971) := rfl
  have hInt23 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-199684158581 : Int) * 1999339096971 = (-199684158581 : Int) * 1999339096971 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G002082P07LogDown = q11EdgeS002G002082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G002082P07LogH0 : Rat := ((131417855395720367145983247602015563352185957117226252325144852215374488588371781575731283498036124842877864594718586811492964 : Rat) / 130979721168861706153963298912744879145343869045866534481051079186768830124306093991994925864456290086829734989073990039175795)
def q11EdgeS002G002082P07LogH1 : Rat := ((10988033027900870161324785853495439358993391073678171496549321116136769323624780012470552183787599929 : Rat) / 32766582247620942690925637986996081480501847917598777280508095522282975541160112710944410217044049995)
def q11EdgeS002G002082P07LogH2 : Rat := ((1651184641133563239252042886582368092390822215273492815503401481653799489824 : Rat) / 8197062129991390131261432259017777342177491463226978988495405548860138516195)
def q11EdgeS002G002082P07LogH3 : Rat := ((59047424642219039859521543516296564896205180477997 : Rat) / 410124113983951008482390818654123639443102272898879)
def q11EdgeS002G002082P07LogH4 : Rat := ((1641844034819954398463900 : Rat) / 14656975023814983718374417)
def q11EdgeS002G002082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082P07LogP1 : Rat := ((39873763188201955933561 : Rat) / 3997356824676813741374841)
def q11EdgeS002G002082P07LogP2 : Rat := ((1589916990788809409482486337304036495046140721 : Rat) / 15978861583790299031781460467043778160120867775281)
def q11EdgeS002G002082P07LogP3 : Rat := ((63395973579611656884330031689190378214109014472728236249079732637481 : Rat) / 63873211402530312711128043576761901367616816596573862248016147133975105321)
def q11EdgeS002G002082P07LogP4 : Rat := ((2527836037598943064638364554733225644499356360126119438436388133243599905181354756134399841 : Rat) / 255324017513929423565654321976592842705209204552717745042920224848958250970078800345021378314628961)
def q11EdgeS002G002082P07LogP5 : Rat := ((100794335541823031365347558758571631144643410988430265719788978793898302767382747016999821141324703319475604963801 : Rat) / 1020621203913208099901012718800609447885796382175583385566631785870925949020566966171389032710049013663608324590186935370201)
def q11EdgeS002G002082P07LogP6 : Rat := ((4019049466106819236598174420312440236090716380435932426253395945843642062745985268658644490921959987591094035644754437791017676566025361 : Rat) / 4079787134872328357418379802109946257140177562995549848715280787680327941110033638512408071434570238704203254404885097593027253216565219773042513041)
theorem q11EdgeS002G002082P07LogH6_exact : hsum (q11EdgeS002G002082P07LogY ^ 2) 6 0 = q11EdgeS002G002082P07LogH6 := by
  have hBridge1 : q11EdgeS002G002082P07LogY = N3.frac (-199684158581) (1999339096971) := rfl
  have hInt2 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199684158581 : Int) * (-199684158581 : Int) * (3997356824676813741374841 : Int) = (39873763188201955933561 : Int) * 1999339096971 * 1999339096971 := rfl
  have hBridge6 : (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) = N3.frac (39873763188201955933561) (3997356824676813741374841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P07LogY ^ 2) = (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) := pow_two q11EdgeS002G002082P07LogY
  have hBridge8 : (q11EdgeS002G002082P07LogY ^ 2) = N3.frac (39873763188201955933561) (3997356824676813741374841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G002082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G002082P07LogH5_exact : hsum (q11EdgeS002G002082P07LogY ^ 2) 5 1 = q11EdgeS002G002082P07LogH5 := by
  have hBridge1 : q11EdgeS002G002082P07LogY = N3.frac (-199684158581) (1999339096971) := rfl
  have hInt2 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199684158581 : Int) * (-199684158581 : Int) * (3997356824676813741374841 : Int) = (39873763188201955933561 : Int) * 1999339096971 * 1999339096971 := rfl
  have hBridge6 : (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) = N3.frac (39873763188201955933561) (3997356824676813741374841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P07LogY ^ 2) = (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) := pow_two q11EdgeS002G002082P07LogY
  have hBridge8 : (q11EdgeS002G002082P07LogY ^ 2) = N3.frac (39873763188201955933561) (3997356824676813741374841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39873763188201955933561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3997356824676813741374841 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G002082P07LogY ^ 2) * q11EdgeS002G002082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082P07LogY ^ 2) * q11EdgeS002G002082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082P07LogY ^ 2) * q11EdgeS002G002082P07LogH6)) = q11EdgeS002G002082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P07LogY ^ 2) 5 0 q11EdgeS002G002082P07LogH6 q11EdgeS002G002082P07LogH5 q11EdgeS002G002082P07LogH6_exact hBridge32
theorem q11EdgeS002G002082P07LogH4_exact : hsum (q11EdgeS002G002082P07LogY ^ 2) 4 2 = q11EdgeS002G002082P07LogH4 := by
  have hBridge1 : q11EdgeS002G002082P07LogY = N3.frac (-199684158581) (1999339096971) := rfl
  have hInt2 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199684158581 : Int) * (-199684158581 : Int) * (3997356824676813741374841 : Int) = (39873763188201955933561 : Int) * 1999339096971 * 1999339096971 := rfl
  have hBridge6 : (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) = N3.frac (39873763188201955933561) (3997356824676813741374841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P07LogY ^ 2) = (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) := pow_two q11EdgeS002G002082P07LogY
  have hBridge8 : (q11EdgeS002G002082P07LogY ^ 2) = N3.frac (39873763188201955933561) (3997356824676813741374841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P07LogH4 = N3.frac (1641844034819954398463900) (14656975023814983718374417) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43970925071444951155123251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39873763188201955933561 : Int) * (1 : Int) * (43970925071444951155123251 : Int) = (39873763188201955933561 : Int) * 3997356824676813741374841 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G002082P07LogY ^ 2) * q11EdgeS002G002082P07LogH5) = N3.frac (39873763188201955933561) (43970925071444951155123251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43970925071444951155123251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14656975023814983718374417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43970925071444951155123251 + (39873763188201955933561 : Int) * 9) * (14656975023814983718374417 : Int) = (1641844034819954398463900 : Int) * 9 * 43970925071444951155123251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082P07LogY ^ 2) * q11EdgeS002G002082P07LogH5)) = N3.frac (1641844034819954398463900) (14656975023814983718374417) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14656975023814983718374417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14656975023814983718374417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1641844034819954398463900 : Int) * 14656975023814983718374417 = (1641844034819954398463900 : Int) * 14656975023814983718374417 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082P07LogY ^ 2) * q11EdgeS002G002082P07LogH5)) = q11EdgeS002G002082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P07LogY ^ 2) 4 1 q11EdgeS002G002082P07LogH5 q11EdgeS002G002082P07LogH4 q11EdgeS002G002082P07LogH5_exact hBridge32
theorem q11EdgeS002G002082P07LogH3_exact : hsum (q11EdgeS002G002082P07LogY ^ 2) 3 3 = q11EdgeS002G002082P07LogH3 := by
  have hBridge1 : q11EdgeS002G002082P07LogY = N3.frac (-199684158581) (1999339096971) := rfl
  have hInt2 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199684158581 : Int) * (-199684158581 : Int) * (3997356824676813741374841 : Int) = (39873763188201955933561 : Int) * 1999339096971 * 1999339096971 := rfl
  have hBridge6 : (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) = N3.frac (39873763188201955933561) (3997356824676813741374841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P07LogY ^ 2) = (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) := pow_two q11EdgeS002G002082P07LogY
  have hBridge8 : (q11EdgeS002G002082P07LogY ^ 2) = N3.frac (39873763188201955933561) (3997356824676813741374841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P07LogH3 = N3.frac (59047424642219039859521543516296564896205180477997) (410124113983951008482390818654123639443102272898879) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P07LogH4 = N3.frac (1641844034819954398463900) (14656975023814983718374417) := rfl
  have hInt19 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14656975023814983718374417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58589159140564429783198688379160519920443181842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39873763188201955933561 : Int) * (1641844034819954398463900 : Int) * (58589159140564429783198688379160519920443181842697 : Int) = (65466500236372868046122162448006425108856947900 : Int) * 3997356824676813741374841 * 14656975023814983718374417 := rfl
  have hBridge23 : ((q11EdgeS002G002082P07LogY ^ 2) * q11EdgeS002G002082P07LogH4) = N3.frac (65466500236372868046122162448006425108856947900) (58589159140564429783198688379160519920443181842697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58589159140564429783198688379160519920443181842697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (410124113983951008482390818654123639443102272898879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58589159140564429783198688379160519920443181842697 + (65466500236372868046122162448006425108856947900 : Int) * 7) * (410124113983951008482390818654123639443102272898879 : Int) = (59047424642219039859521543516296564896205180477997 : Int) * 7 * 58589159140564429783198688379160519920443181842697 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082P07LogY ^ 2) * q11EdgeS002G002082P07LogH4)) = N3.frac (59047424642219039859521543516296564896205180477997) (410124113983951008482390818654123639443102272898879) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (410124113983951008482390818654123639443102272898879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (410124113983951008482390818654123639443102272898879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59047424642219039859521543516296564896205180477997 : Int) * 410124113983951008482390818654123639443102272898879 = (59047424642219039859521543516296564896205180477997 : Int) * 410124113983951008482390818654123639443102272898879 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082P07LogY ^ 2) * q11EdgeS002G002082P07LogH4)) = q11EdgeS002G002082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P07LogY ^ 2) 3 2 q11EdgeS002G002082P07LogH4 q11EdgeS002G002082P07LogH3 q11EdgeS002G002082P07LogH4_exact hBridge32
theorem q11EdgeS002G002082P07LogH2_exact : hsum (q11EdgeS002G002082P07LogY ^ 2) 2 4 = q11EdgeS002G002082P07LogH2 := by
  have hBridge1 : q11EdgeS002G002082P07LogY = N3.frac (-199684158581) (1999339096971) := rfl
  have hInt2 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199684158581 : Int) * (-199684158581 : Int) * (3997356824676813741374841 : Int) = (39873763188201955933561 : Int) * 1999339096971 * 1999339096971 := rfl
  have hBridge6 : (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) = N3.frac (39873763188201955933561) (3997356824676813741374841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P07LogY ^ 2) = (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) := pow_two q11EdgeS002G002082P07LogY
  have hBridge8 : (q11EdgeS002G002082P07LogY ^ 2) = N3.frac (39873763188201955933561) (3997356824676813741374841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P07LogH2 = N3.frac (1651184641133563239252042886582368092390822215273492815503401481653799489824) (8197062129991390131261432259017777342177491463226978988495405548860138516195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P07LogH3 = N3.frac (59047424642219039859521543516296564896205180477997) (410124113983951008482390818654123639443102272898879) := rfl
  have hInt19 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (410124113983951008482390818654123639443102272898879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1639412425998278026252286451803555468435498292645395797699081109772027703239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39873763188201955933561 : Int) * (59047424642219039859521543516296564896205180477997 : Int) * (1639412425998278026252286451803555468435498292645395797699081109772027703239 : Int) = (2354443027057042599951286955762524791064784525619403560864074376354357317 : Int) * 3997356824676813741374841 * 410124113983951008482390818654123639443102272898879 := rfl
  have hBridge23 : ((q11EdgeS002G002082P07LogY ^ 2) * q11EdgeS002G002082P07LogH3) = N3.frac (2354443027057042599951286955762524791064784525619403560864074376354357317) (1639412425998278026252286451803555468435498292645395797699081109772027703239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1639412425998278026252286451803555468435498292645395797699081109772027703239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8197062129991390131261432259017777342177491463226978988495405548860138516195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1639412425998278026252286451803555468435498292645395797699081109772027703239 + (2354443027057042599951286955762524791064784525619403560864074376354357317 : Int) * 5) * (8197062129991390131261432259017777342177491463226978988495405548860138516195 : Int) = (1651184641133563239252042886582368092390822215273492815503401481653799489824 : Int) * 5 * 1639412425998278026252286451803555468435498292645395797699081109772027703239 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082P07LogY ^ 2) * q11EdgeS002G002082P07LogH3)) = N3.frac (1651184641133563239252042886582368092390822215273492815503401481653799489824) (8197062129991390131261432259017777342177491463226978988495405548860138516195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8197062129991390131261432259017777342177491463226978988495405548860138516195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8197062129991390131261432259017777342177491463226978988495405548860138516195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1651184641133563239252042886582368092390822215273492815503401481653799489824 : Int) * 8197062129991390131261432259017777342177491463226978988495405548860138516195 = (1651184641133563239252042886582368092390822215273492815503401481653799489824 : Int) * 8197062129991390131261432259017777342177491463226978988495405548860138516195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082P07LogY ^ 2) * q11EdgeS002G002082P07LogH3)) = q11EdgeS002G002082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P07LogY ^ 2) 2 3 q11EdgeS002G002082P07LogH3 q11EdgeS002G002082P07LogH2 q11EdgeS002G002082P07LogH3_exact hBridge32
theorem q11EdgeS002G002082P07LogH1_exact : hsum (q11EdgeS002G002082P07LogY ^ 2) 1 5 = q11EdgeS002G002082P07LogH1 := by
  have hBridge1 : q11EdgeS002G002082P07LogY = N3.frac (-199684158581) (1999339096971) := rfl
  have hInt2 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199684158581 : Int) * (-199684158581 : Int) * (3997356824676813741374841 : Int) = (39873763188201955933561 : Int) * 1999339096971 * 1999339096971 := rfl
  have hBridge6 : (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) = N3.frac (39873763188201955933561) (3997356824676813741374841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P07LogY ^ 2) = (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) := pow_two q11EdgeS002G002082P07LogY
  have hBridge8 : (q11EdgeS002G002082P07LogY ^ 2) = N3.frac (39873763188201955933561) (3997356824676813741374841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P07LogH1 = N3.frac (10988033027900870161324785853495439358993391073678171496549321116136769323624780012470552183787599929) (32766582247620942690925637986996081480501847917598777280508095522282975541160112710944410217044049995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P07LogH2 = N3.frac (1651184641133563239252042886582368092390822215273492815503401481653799489824) (8197062129991390131261432259017777342177491463226978988495405548860138516195) := rfl
  have hInt19 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8197062129991390131261432259017777342177491463226978988495405548860138516195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32766582247620942690925637986996081480501847917598777280508095522282975541160112710944410217044049995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39873763188201955933561 : Int) * (1651184641133563239252042886582368092390822215273492815503401481653799489824 : Int) * (32766582247620942690925637986996081480501847917598777280508095522282975541160112710944410217044049995 : Int) = (65838945360555931016239857830078865492775101145245736379955942042444143238075775489082111439583264 : Int) * 3997356824676813741374841 * 8197062129991390131261432259017777342177491463226978988495405548860138516195 := rfl
  have hBridge23 : ((q11EdgeS002G002082P07LogY ^ 2) * q11EdgeS002G002082P07LogH2) = N3.frac (65838945360555931016239857830078865492775101145245736379955942042444143238075775489082111439583264) (32766582247620942690925637986996081480501847917598777280508095522282975541160112710944410217044049995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32766582247620942690925637986996081480501847917598777280508095522282975541160112710944410217044049995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32766582247620942690925637986996081480501847917598777280508095522282975541160112710944410217044049995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32766582247620942690925637986996081480501847917598777280508095522282975541160112710944410217044049995 + (65838945360555931016239857830078865492775101145245736379955942042444143238075775489082111439583264 : Int) * 3) * (32766582247620942690925637986996081480501847917598777280508095522282975541160112710944410217044049995 : Int) = (10988033027900870161324785853495439358993391073678171496549321116136769323624780012470552183787599929 : Int) * 3 * 32766582247620942690925637986996081480501847917598777280508095522282975541160112710944410217044049995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082P07LogY ^ 2) * q11EdgeS002G002082P07LogH2)) = N3.frac (10988033027900870161324785853495439358993391073678171496549321116136769323624780012470552183787599929) (32766582247620942690925637986996081480501847917598777280508095522282975541160112710944410217044049995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32766582247620942690925637986996081480501847917598777280508095522282975541160112710944410217044049995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32766582247620942690925637986996081480501847917598777280508095522282975541160112710944410217044049995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10988033027900870161324785853495439358993391073678171496549321116136769323624780012470552183787599929 : Int) * 32766582247620942690925637986996081480501847917598777280508095522282975541160112710944410217044049995 = (10988033027900870161324785853495439358993391073678171496549321116136769323624780012470552183787599929 : Int) * 32766582247620942690925637986996081480501847917598777280508095522282975541160112710944410217044049995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082P07LogY ^ 2) * q11EdgeS002G002082P07LogH2)) = q11EdgeS002G002082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P07LogY ^ 2) 1 4 q11EdgeS002G002082P07LogH2 q11EdgeS002G002082P07LogH1 q11EdgeS002G002082P07LogH2_exact hBridge32
theorem q11EdgeS002G002082P07LogH0_exact : hsum (q11EdgeS002G002082P07LogY ^ 2) 0 6 = q11EdgeS002G002082P07LogH0 := by
  have hBridge1 : q11EdgeS002G002082P07LogY = N3.frac (-199684158581) (1999339096971) := rfl
  have hInt2 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199684158581 : Int) * (-199684158581 : Int) * (3997356824676813741374841 : Int) = (39873763188201955933561 : Int) * 1999339096971 * 1999339096971 := rfl
  have hBridge6 : (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) = N3.frac (39873763188201955933561) (3997356824676813741374841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P07LogY ^ 2) = (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) := pow_two q11EdgeS002G002082P07LogY
  have hBridge8 : (q11EdgeS002G002082P07LogY ^ 2) = N3.frac (39873763188201955933561) (3997356824676813741374841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P07LogH0 = N3.frac (131417855395720367145983247602015563352185957117226252325144852215374488588371781575731283498036124842877864594718586811492964) (130979721168861706153963298912744879145343869045866534481051079186768830124306093991994925864456290086829734989073990039175795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P07LogH1 = N3.frac (10988033027900870161324785853495439358993391073678171496549321116136769323624780012470552183787599929) (32766582247620942690925637986996081480501847917598777280508095522282975541160112710944410217044049995) := rfl
  have hInt19 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32766582247620942690925637986996081480501847917598777280508095522282975541160112710944410217044049995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130979721168861706153963298912744879145343869045866534481051079186768830124306093991994925864456290086829734989073990039175795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39873763188201955933561 : Int) * (10988033027900870161324785853495439358993391073678171496549321116136769323624780012470552183787599929 : Int) * (130979721168861706153963298912744879145343869045866534481051079186768830124306093991994925864456290086829734989073990039175795 : Int) = (438134226858660992019948689270684206842088071359717844093773028605658464065687583736357633579834756048129605644596772317169 : Int) * 3997356824676813741374841 * 32766582247620942690925637986996081480501847917598777280508095522282975541160112710944410217044049995 := rfl
  have hBridge23 : ((q11EdgeS002G002082P07LogY ^ 2) * q11EdgeS002G002082P07LogH1) = N3.frac (438134226858660992019948689270684206842088071359717844093773028605658464065687583736357633579834756048129605644596772317169) (130979721168861706153963298912744879145343869045866534481051079186768830124306093991994925864456290086829734989073990039175795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130979721168861706153963298912744879145343869045866534481051079186768830124306093991994925864456290086829734989073990039175795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130979721168861706153963298912744879145343869045866534481051079186768830124306093991994925864456290086829734989073990039175795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 130979721168861706153963298912744879145343869045866534481051079186768830124306093991994925864456290086829734989073990039175795 + (438134226858660992019948689270684206842088071359717844093773028605658464065687583736357633579834756048129605644596772317169 : Int) * 1) * (130979721168861706153963298912744879145343869045866534481051079186768830124306093991994925864456290086829734989073990039175795 : Int) = (131417855395720367145983247602015563352185957117226252325144852215374488588371781575731283498036124842877864594718586811492964 : Int) * 1 * 130979721168861706153963298912744879145343869045866534481051079186768830124306093991994925864456290086829734989073990039175795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082P07LogY ^ 2) * q11EdgeS002G002082P07LogH1)) = N3.frac (131417855395720367145983247602015563352185957117226252325144852215374488588371781575731283498036124842877864594718586811492964) (130979721168861706153963298912744879145343869045866534481051079186768830124306093991994925864456290086829734989073990039175795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130979721168861706153963298912744879145343869045866534481051079186768830124306093991994925864456290086829734989073990039175795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130979721168861706153963298912744879145343869045866534481051079186768830124306093991994925864456290086829734989073990039175795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131417855395720367145983247602015563352185957117226252325144852215374488588371781575731283498036124842877864594718586811492964 : Int) * 130979721168861706153963298912744879145343869045866534481051079186768830124306093991994925864456290086829734989073990039175795 = (131417855395720367145983247602015563352185957117226252325144852215374488588371781575731283498036124842877864594718586811492964 : Int) * 130979721168861706153963298912744879145343869045866534481051079186768830124306093991994925864456290086829734989073990039175795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082P07LogY ^ 2) * q11EdgeS002G002082P07LogH1)) = q11EdgeS002G002082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P07LogY ^ 2) 0 5 q11EdgeS002G002082P07LogH1 q11EdgeS002G002082P07LogH0 q11EdgeS002G002082P07LogH1_exact hBridge32
theorem q11EdgeS002G002082P07LogP0_exact : (q11EdgeS002G002082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G002082P07LogP0 := by
  have hBridge1 : q11EdgeS002G002082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G002082P07LogP1_exact : (q11EdgeS002G002082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G002082P07LogP1 := by
  have hBridge1 : q11EdgeS002G002082P07LogP1 = N3.frac (39873763188201955933561) (3997356824676813741374841) := rfl
  have hBridge2 : q11EdgeS002G002082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082P07LogY = N3.frac (-199684158581) (1999339096971) := rfl
  have hInt4 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199684158581 : Int) * (-199684158581 : Int) * (3997356824676813741374841 : Int) = (39873763188201955933561 : Int) * 1999339096971 * 1999339096971 := rfl
  have hBridge8 : (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) = N3.frac (39873763188201955933561) (3997356824676813741374841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P07LogY ^ 2) = (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) := pow_two q11EdgeS002G002082P07LogY
  have hBridge10 : (q11EdgeS002G002082P07LogY ^ 2) = N3.frac (39873763188201955933561) (3997356824676813741374841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39873763188201955933561 : Int) * (3997356824676813741374841 : Int) = (39873763188201955933561 : Int) * 1 * 3997356824676813741374841 := rfl
  have hBridge15 : (q11EdgeS002G002082P07LogP0 * (q11EdgeS002G002082P07LogY ^ 2)) = N3.frac (39873763188201955933561) (3997356824676813741374841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39873763188201955933561 : Int) * 3997356824676813741374841 = (39873763188201955933561 : Int) * 3997356824676813741374841 := rfl
  have hBridge19 : (q11EdgeS002G002082P07LogP0 * (q11EdgeS002G002082P07LogY ^ 2)) = q11EdgeS002G002082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P07LogY ^ 2) 0 q11EdgeS002G002082P07LogP0 q11EdgeS002G002082P07LogP1 q11EdgeS002G002082P07LogP0_exact hBridge19
theorem q11EdgeS002G002082P07LogP2_exact : (q11EdgeS002G002082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G002082P07LogP2 := by
  have hBridge1 : q11EdgeS002G002082P07LogP2 = N3.frac (1589916990788809409482486337304036495046140721) (15978861583790299031781460467043778160120867775281) := rfl
  have hBridge2 : q11EdgeS002G002082P07LogP1 = N3.frac (39873763188201955933561) (3997356824676813741374841) := rfl
  have hBridge3 : q11EdgeS002G002082P07LogY = N3.frac (-199684158581) (1999339096971) := rfl
  have hInt4 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199684158581 : Int) * (-199684158581 : Int) * (3997356824676813741374841 : Int) = (39873763188201955933561 : Int) * 1999339096971 * 1999339096971 := rfl
  have hBridge8 : (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) = N3.frac (39873763188201955933561) (3997356824676813741374841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P07LogY ^ 2) = (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) := pow_two q11EdgeS002G002082P07LogY
  have hBridge10 : (q11EdgeS002G002082P07LogY ^ 2) = N3.frac (39873763188201955933561) (3997356824676813741374841) := hBridge9.trans hBridge8
  have hInt11 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15978861583790299031781460467043778160120867775281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39873763188201955933561 : Int) * (39873763188201955933561 : Int) * (15978861583790299031781460467043778160120867775281 : Int) = (1589916990788809409482486337304036495046140721 : Int) * 3997356824676813741374841 * 3997356824676813741374841 := rfl
  have hBridge15 : (q11EdgeS002G002082P07LogP1 * (q11EdgeS002G002082P07LogY ^ 2)) = N3.frac (1589916990788809409482486337304036495046140721) (15978861583790299031781460467043778160120867775281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15978861583790299031781460467043778160120867775281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15978861583790299031781460467043778160120867775281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1589916990788809409482486337304036495046140721 : Int) * 15978861583790299031781460467043778160120867775281 = (1589916990788809409482486337304036495046140721 : Int) * 15978861583790299031781460467043778160120867775281 := rfl
  have hBridge19 : (q11EdgeS002G002082P07LogP1 * (q11EdgeS002G002082P07LogY ^ 2)) = q11EdgeS002G002082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P07LogY ^ 2) 1 q11EdgeS002G002082P07LogP1 q11EdgeS002G002082P07LogP2 q11EdgeS002G002082P07LogP1_exact hBridge19
theorem q11EdgeS002G002082P07LogP3_exact : (q11EdgeS002G002082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G002082P07LogP3 := by
  have hBridge1 : q11EdgeS002G002082P07LogP3 = N3.frac (63395973579611656884330031689190378214109014472728236249079732637481) (63873211402530312711128043576761901367616816596573862248016147133975105321) := rfl
  have hBridge2 : q11EdgeS002G002082P07LogP2 = N3.frac (1589916990788809409482486337304036495046140721) (15978861583790299031781460467043778160120867775281) := rfl
  have hBridge3 : q11EdgeS002G002082P07LogY = N3.frac (-199684158581) (1999339096971) := rfl
  have hInt4 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199684158581 : Int) * (-199684158581 : Int) * (3997356824676813741374841 : Int) = (39873763188201955933561 : Int) * 1999339096971 * 1999339096971 := rfl
  have hBridge8 : (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) = N3.frac (39873763188201955933561) (3997356824676813741374841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P07LogY ^ 2) = (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) := pow_two q11EdgeS002G002082P07LogY
  have hBridge10 : (q11EdgeS002G002082P07LogY ^ 2) = N3.frac (39873763188201955933561) (3997356824676813741374841) := hBridge9.trans hBridge8
  have hInt11 : (15978861583790299031781460467043778160120867775281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63873211402530312711128043576761901367616816596573862248016147133975105321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1589916990788809409482486337304036495046140721 : Int) * (39873763188201955933561 : Int) * (63873211402530312711128043576761901367616816596573862248016147133975105321 : Int) = (63395973579611656884330031689190378214109014472728236249079732637481 : Int) * 15978861583790299031781460467043778160120867775281 * 3997356824676813741374841 := rfl
  have hBridge15 : (q11EdgeS002G002082P07LogP2 * (q11EdgeS002G002082P07LogY ^ 2)) = N3.frac (63395973579611656884330031689190378214109014472728236249079732637481) (63873211402530312711128043576761901367616816596573862248016147133975105321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63873211402530312711128043576761901367616816596573862248016147133975105321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63873211402530312711128043576761901367616816596573862248016147133975105321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63395973579611656884330031689190378214109014472728236249079732637481 : Int) * 63873211402530312711128043576761901367616816596573862248016147133975105321 = (63395973579611656884330031689190378214109014472728236249079732637481 : Int) * 63873211402530312711128043576761901367616816596573862248016147133975105321 := rfl
  have hBridge19 : (q11EdgeS002G002082P07LogP2 * (q11EdgeS002G002082P07LogY ^ 2)) = q11EdgeS002G002082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P07LogY ^ 2) 2 q11EdgeS002G002082P07LogP2 q11EdgeS002G002082P07LogP3 q11EdgeS002G002082P07LogP2_exact hBridge19
theorem q11EdgeS002G002082P07LogP4_exact : (q11EdgeS002G002082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G002082P07LogP4 := by
  have hBridge1 : q11EdgeS002G002082P07LogP4 = N3.frac (2527836037598943064638364554733225644499356360126119438436388133243599905181354756134399841) (255324017513929423565654321976592842705209204552717745042920224848958250970078800345021378314628961) := rfl
  have hBridge2 : q11EdgeS002G002082P07LogP3 = N3.frac (63395973579611656884330031689190378214109014472728236249079732637481) (63873211402530312711128043576761901367616816596573862248016147133975105321) := rfl
  have hBridge3 : q11EdgeS002G002082P07LogY = N3.frac (-199684158581) (1999339096971) := rfl
  have hInt4 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199684158581 : Int) * (-199684158581 : Int) * (3997356824676813741374841 : Int) = (39873763188201955933561 : Int) * 1999339096971 * 1999339096971 := rfl
  have hBridge8 : (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) = N3.frac (39873763188201955933561) (3997356824676813741374841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P07LogY ^ 2) = (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) := pow_two q11EdgeS002G002082P07LogY
  have hBridge10 : (q11EdgeS002G002082P07LogY ^ 2) = N3.frac (39873763188201955933561) (3997356824676813741374841) := hBridge9.trans hBridge8
  have hInt11 : (63873211402530312711128043576761901367616816596573862248016147133975105321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (255324017513929423565654321976592842705209204552717745042920224848958250970078800345021378314628961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63395973579611656884330031689190378214109014472728236249079732637481 : Int) * (39873763188201955933561 : Int) * (255324017513929423565654321976592842705209204552717745042920224848958250970078800345021378314628961 : Int) = (2527836037598943064638364554733225644499356360126119438436388133243599905181354756134399841 : Int) * 63873211402530312711128043576761901367616816596573862248016147133975105321 * 3997356824676813741374841 := rfl
  have hBridge15 : (q11EdgeS002G002082P07LogP3 * (q11EdgeS002G002082P07LogY ^ 2)) = N3.frac (2527836037598943064638364554733225644499356360126119438436388133243599905181354756134399841) (255324017513929423565654321976592842705209204552717745042920224848958250970078800345021378314628961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (255324017513929423565654321976592842705209204552717745042920224848958250970078800345021378314628961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (255324017513929423565654321976592842705209204552717745042920224848958250970078800345021378314628961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2527836037598943064638364554733225644499356360126119438436388133243599905181354756134399841 : Int) * 255324017513929423565654321976592842705209204552717745042920224848958250970078800345021378314628961 = (2527836037598943064638364554733225644499356360126119438436388133243599905181354756134399841 : Int) * 255324017513929423565654321976592842705209204552717745042920224848958250970078800345021378314628961 := rfl
  have hBridge19 : (q11EdgeS002G002082P07LogP3 * (q11EdgeS002G002082P07LogY ^ 2)) = q11EdgeS002G002082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P07LogY ^ 2) 3 q11EdgeS002G002082P07LogP3 q11EdgeS002G002082P07LogP4 q11EdgeS002G002082P07LogP3_exact hBridge19
theorem q11EdgeS002G002082P07LogP5_exact : (q11EdgeS002G002082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G002082P07LogP5 := by
  have hBridge1 : q11EdgeS002G002082P07LogP5 = N3.frac (100794335541823031365347558758571631144643410988430265719788978793898302767382747016999821141324703319475604963801) (1020621203913208099901012718800609447885796382175583385566631785870925949020566966171389032710049013663608324590186935370201) := rfl
  have hBridge2 : q11EdgeS002G002082P07LogP4 = N3.frac (2527836037598943064638364554733225644499356360126119438436388133243599905181354756134399841) (255324017513929423565654321976592842705209204552717745042920224848958250970078800345021378314628961) := rfl
  have hBridge3 : q11EdgeS002G002082P07LogY = N3.frac (-199684158581) (1999339096971) := rfl
  have hInt4 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199684158581 : Int) * (-199684158581 : Int) * (3997356824676813741374841 : Int) = (39873763188201955933561 : Int) * 1999339096971 * 1999339096971 := rfl
  have hBridge8 : (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) = N3.frac (39873763188201955933561) (3997356824676813741374841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P07LogY ^ 2) = (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) := pow_two q11EdgeS002G002082P07LogY
  have hBridge10 : (q11EdgeS002G002082P07LogY ^ 2) = N3.frac (39873763188201955933561) (3997356824676813741374841) := hBridge9.trans hBridge8
  have hInt11 : (255324017513929423565654321976592842705209204552717745042920224848958250970078800345021378314628961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1020621203913208099901012718800609447885796382175583385566631785870925949020566966171389032710049013663608324590186935370201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2527836037598943064638364554733225644499356360126119438436388133243599905181354756134399841 : Int) * (39873763188201955933561 : Int) * (1020621203913208099901012718800609447885796382175583385566631785870925949020566966171389032710049013663608324590186935370201 : Int) = (100794335541823031365347558758571631144643410988430265719788978793898302767382747016999821141324703319475604963801 : Int) * 255324017513929423565654321976592842705209204552717745042920224848958250970078800345021378314628961 * 3997356824676813741374841 := rfl
  have hBridge15 : (q11EdgeS002G002082P07LogP4 * (q11EdgeS002G002082P07LogY ^ 2)) = N3.frac (100794335541823031365347558758571631144643410988430265719788978793898302767382747016999821141324703319475604963801) (1020621203913208099901012718800609447885796382175583385566631785870925949020566966171389032710049013663608324590186935370201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1020621203913208099901012718800609447885796382175583385566631785870925949020566966171389032710049013663608324590186935370201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1020621203913208099901012718800609447885796382175583385566631785870925949020566966171389032710049013663608324590186935370201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100794335541823031365347558758571631144643410988430265719788978793898302767382747016999821141324703319475604963801 : Int) * 1020621203913208099901012718800609447885796382175583385566631785870925949020566966171389032710049013663608324590186935370201 = (100794335541823031365347558758571631144643410988430265719788978793898302767382747016999821141324703319475604963801 : Int) * 1020621203913208099901012718800609447885796382175583385566631785870925949020566966171389032710049013663608324590186935370201 := rfl
  have hBridge19 : (q11EdgeS002G002082P07LogP4 * (q11EdgeS002G002082P07LogY ^ 2)) = q11EdgeS002G002082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P07LogY ^ 2) 4 q11EdgeS002G002082P07LogP4 q11EdgeS002G002082P07LogP5 q11EdgeS002G002082P07LogP4_exact hBridge19
theorem q11EdgeS002G002082P07LogP6_exact : (q11EdgeS002G002082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G002082P07LogP6 := by
  have hBridge1 : q11EdgeS002G002082P07LogP6 = N3.frac (4019049466106819236598174420312440236090716380435932426253395945843642062745985268658644490921959987591094035644754437791017676566025361) (4079787134872328357418379802109946257140177562995549848715280787680327941110033638512408071434570238704203254404885097593027253216565219773042513041) := rfl
  have hBridge2 : q11EdgeS002G002082P07LogP5 = N3.frac (100794335541823031365347558758571631144643410988430265719788978793898302767382747016999821141324703319475604963801) (1020621203913208099901012718800609447885796382175583385566631785870925949020566966171389032710049013663608324590186935370201) := rfl
  have hBridge3 : q11EdgeS002G002082P07LogY = N3.frac (-199684158581) (1999339096971) := rfl
  have hInt4 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199684158581 : Int) * (-199684158581 : Int) * (3997356824676813741374841 : Int) = (39873763188201955933561 : Int) * 1999339096971 * 1999339096971 := rfl
  have hBridge8 : (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) = N3.frac (39873763188201955933561) (3997356824676813741374841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P07LogY ^ 2) = (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) := pow_two q11EdgeS002G002082P07LogY
  have hBridge10 : (q11EdgeS002G002082P07LogY ^ 2) = N3.frac (39873763188201955933561) (3997356824676813741374841) := hBridge9.trans hBridge8
  have hInt11 : (1020621203913208099901012718800609447885796382175583385566631785870925949020566966171389032710049013663608324590186935370201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4079787134872328357418379802109946257140177562995549848715280787680327941110033638512408071434570238704203254404885097593027253216565219773042513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100794335541823031365347558758571631144643410988430265719788978793898302767382747016999821141324703319475604963801 : Int) * (39873763188201955933561 : Int) * (4079787134872328357418379802109946257140177562995549848715280787680327941110033638512408071434570238704203254404885097593027253216565219773042513041 : Int) = (4019049466106819236598174420312440236090716380435932426253395945843642062745985268658644490921959987591094035644754437791017676566025361 : Int) * 1020621203913208099901012718800609447885796382175583385566631785870925949020566966171389032710049013663608324590186935370201 * 3997356824676813741374841 := rfl
  have hBridge15 : (q11EdgeS002G002082P07LogP5 * (q11EdgeS002G002082P07LogY ^ 2)) = N3.frac (4019049466106819236598174420312440236090716380435932426253395945843642062745985268658644490921959987591094035644754437791017676566025361) (4079787134872328357418379802109946257140177562995549848715280787680327941110033638512408071434570238704203254404885097593027253216565219773042513041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4079787134872328357418379802109946257140177562995549848715280787680327941110033638512408071434570238704203254404885097593027253216565219773042513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4079787134872328357418379802109946257140177562995549848715280787680327941110033638512408071434570238704203254404885097593027253216565219773042513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4019049466106819236598174420312440236090716380435932426253395945843642062745985268658644490921959987591094035644754437791017676566025361 : Int) * 4079787134872328357418379802109946257140177562995549848715280787680327941110033638512408071434570238704203254404885097593027253216565219773042513041 = (4019049466106819236598174420312440236090716380435932426253395945843642062745985268658644490921959987591094035644754437791017676566025361 : Int) * 4079787134872328357418379802109946257140177562995549848715280787680327941110033638512408071434570238704203254404885097593027253216565219773042513041 := rfl
  have hBridge19 : (q11EdgeS002G002082P07LogP5 * (q11EdgeS002G002082P07LogY ^ 2)) = q11EdgeS002G002082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P07LogY ^ 2) 5 q11EdgeS002G002082P07LogP5 q11EdgeS002G002082P07LogP6 q11EdgeS002G002082P07LogP5_exact hBridge19
def q11EdgeS002G002082P07LogPositive : QI := ⟨((270880543999 : Rat) / 549755813888), ((541761088001 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G002082P07LogPositive_exact : logPos q11EdgeS002G002082P07LogArgument q11EdgeS002G002082P07LogK = q11EdgeS002G002082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G002082P07LogArgument q11EdgeS002G002082P07LogK q11EdgeS002G002082P07LogDown q11EdgeS002G002082P07LogUp q11EdgeS002G002082P07LogY q11EdgeS002G002082P07LogH0 q11EdgeS002G002082P07LogP6 q11EdgeS002G002082P07LogPositive
    q11EdgeS002G002082P07LogDown_exact q11EdgeS002G002082P07LogUp_exact q11EdgeS002G002082P07LogY_exact q11EdgeS002G002082P07LogH0_exact q11EdgeS002G002082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P07LogDown = N3.frac (899827469195) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G002082P07LogUp = N3.frac (224956867299) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G002082P07LogY = N3.frac (-199684158581) (1999339096971) := rfl
  have hBridge7 : q11EdgeS002G002082P07LogH0 = N3.frac (131417855395720367145983247602015563352185957117226252325144852215374488588371781575731283498036124842877864594718586811492964) (130979721168861706153963298912744879145343869045866534481051079186768830124306093991994925864456290086829734989073990039175795) := rfl
  have hBridge8 : q11EdgeS002G002082P07LogP6 = N3.frac (4019049466106819236598174420312440236090716380435932426253395945843642062745985268658644490921959987591094035644754437791017676566025361) (4079787134872328357418379802109946257140177562995549848715280787680327941110033638512408071434570238704203254404885097593027253216565219773042513041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (899827469195 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 899827469194 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G002082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1999339096971 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1999339096970 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-199684158581 : Int) * 1 < (0 : Int) * 1999339096971 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199684158580 rfl
  have hBridge16 : q11EdgeS002G002082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G002082P07LogY) = N3.frac (199684158581) (1999339096971) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-199684158581) (1999339096971))
  have hInt18 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (130979721168861706153963298912744879145343869045866534481051079186768830124306093991994925864456290086829734989073990039175795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (261872877443265336185847335540883492793356341397434076429533898772199405872060247639947383580656130568102981533286433796429582888421016945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-199684158581 : Int) * (131417855395720367145983247602015563352185957117226252325144852215374488588371781575731283498036124842877864594718586811492964 : Int) * (261872877443265336185847335540883492793356341397434076429533898772199405872060247639947383580656130568102981533286433796429582888421016945 : Int) = (-26242063877213952301910061191330263727647952613997472576150544643570648545582205664753819675064513955191937222146431583934376176741724084 : Int) * 1999339096971 * 130979721168861706153963298912744879145343869045866534481051079186768830124306093991994925864456290086829734989073990039175795 := rfl
  have hBridge22 : (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogH0) = N3.frac (-26242063877213952301910061191330263727647952613997472576150544643570648545582205664753819675064513955191937222146431583934376176741724084) (261872877443265336185847335540883492793356341397434076429533898772199405872060247639947383580656130568102981533286433796429582888421016945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (261872877443265336185847335540883492793356341397434076429533898772199405872060247639947383580656130568102981533286433796429582888421016945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (261872877443265336185847335540883492793356341397434076429533898772199405872060247639947383580656130568102981533286433796429582888421016945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-26242063877213952301910061191330263727647952613997472576150544643570648545582205664753819675064513955191937222146431583934376176741724084 : Int) * (261872877443265336185847335540883492793356341397434076429533898772199405872060247639947383580656130568102981533286433796429582888421016945 : Int) = (-52484127754427904603820122382660527455295905227994945152301089287141297091164411329507639350129027910383874444292863167868752353483448168 : Int) * 1 * 261872877443265336185847335540883492793356341397434076429533898772199405872060247639947383580656130568102981533286433796429582888421016945 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogH0)) = N3.frac (-52484127754427904603820122382660527455295905227994945152301089287141297091164411329507639350129027910383874444292863167868752353483448168) (261872877443265336185847335540883492793356341397434076429533898772199405872060247639947383580656130568102981533286433796429582888421016945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4079787134872328357418379802109946257140177562995549848715280787680327941110033638512408071434570238704203254404885097593027253216565219773042513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8156877926069544361497059202388405630207983969762118100222025154529492447600074322170831401320645321562333647843902349032658314112200061599360971592585431098811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (199684158581 : Int) * (4019049466106819236598174420312440236090716380435932426253395945843642062745985268658644490921959987591094035644754437791017676566025361 : Int) * (8156877926069544361497059202388405630207983969762118100222025154529492447600074322170831401320645321562333647843902349032658314112200061599360971592585431098811 : Int) = (802540510934957477126371219920767063670623689212863056514583203739624309487971274707922655681762673057476813596970411736665073064784375702791772741 : Int) * 1999339096971 * 4079787134872328357418379802109946257140177562995549848715280787680327941110033638512408071434570238704203254404885097593027253216565219773042513041 := rfl
  have hBridge32 : ((-q11EdgeS002G002082P07LogY) * q11EdgeS002G002082P07LogP6) = N3.frac (802540510934957477126371219920767063670623689212863056514583203739624309487971274707922655681762673057476813596970411736665073064784375702791772741) (8156877926069544361497059202388405630207983969762118100222025154529492447600074322170831401320645321562333647843902349032658314112200061599360971592585431098811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1999339096971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-199684158581 : Int) * (-199684158581 : Int) * (3997356824676813741374841 : Int) = (39873763188201955933561 : Int) * 1999339096971 * 1999339096971 := rfl
  have hBridge37 : (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) = N3.frac (39873763188201955933561) (3997356824676813741374841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G002082P07LogY ^ 2) = (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogY) := pow_two q11EdgeS002G002082P07LogY
  have hBridge39 : (q11EdgeS002G002082P07LogY ^ 2) = N3.frac (39873763188201955933561) (3997356824676813741374841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3997356824676813741374841 - (39873763188201955933561 : Int) * 1) * (3997356824676813741374841 : Int) = (3957483061488611785441280 : Int) * 1 * 3997356824676813741374841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G002082P07LogY ^ 2)) = N3.frac (3957483061488611785441280) (3997356824676813741374841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8156877926069544361497059202388405630207983969762118100222025154529492447600074322170831401320645321562333647843902349032658314112200061599360971592585431098811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3997356824676813741374841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8075512805805239459923328990926642454122901536640695886845571761185884732702810977681870055858459520506898087086670144766454038323023767977948809633876284538880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3957483061488611785441280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (802540510934957477126371219920767063670623689212863056514583203739624309487971274707922655681762673057476813596970411736665073064784375702791772741 : Int) * 3997356824676813741374841 * (8075512805805239459923328990926642454122901536640695886845571761185884732702810977681870055858459520506898087086670144766454038323023767977948809633876284538880 : Int) = (802540510934957477126371219920767063670623689212863056514583203739624309487971274707922655681762673057476813596970411736665073064784375702791772741 : Int) * 8156877926069544361497059202388405630207983969762118100222025154529492447600074322170831401320645321562333647843902349032658314112200061599360971592585431098811 * (3957483061488611785441280 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G002082P07LogY) * q11EdgeS002G002082P07LogP6) / ((1 : Rat) - (q11EdgeS002G002082P07LogY ^ 2))) = N3.frac (802540510934957477126371219920767063670623689212863056514583203739624309487971274707922655681762673057476813596970411736665073064784375702791772741) (8075512805805239459923328990926642454122901536640695886845571761185884732702810977681870055858459520506898087086670144766454038323023767977948809633876284538880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8075512805805239459923328990926642454122901536640695886845571761185884732702810977681870055858459520506898087086670144766454038323023767977948809633876284538880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4037756402902619729961664495463321227061450768320347943422785880592942366351405488840935027929229760253449043543335072383227019161511883988974404816938142269440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (802540510934957477126371219920767063670623689212863056514583203739624309487971274707922655681762673057476813596970411736665073064784375702791772741 : Int) * (4037756402902619729961664495463321227061450768320347943422785880592942366351405488840935027929229760253449043543335072383227019161511883988974404816938142269440 : Int) = (802540510934957477126371219920767063670623689212863056514583203739624309487971274707922655681762673057476813596970411736665073064784375702791772741 : Int) * 1 * 8075512805805239459923328990926642454122901536640695886845571761185884732702810977681870055858459520506898087086670144766454038323023767977948809633876284538880 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G002082P07LogY) * q11EdgeS002G002082P07LogP6) / ((1 : Rat) - (q11EdgeS002G002082P07LogY ^ 2)))) = N3.frac (802540510934957477126371219920767063670623689212863056514583203739624309487971274707922655681762673057476813596970411736665073064784375702791772741) (4037756402902619729961664495463321227061450768320347943422785880592942366351405488840935027929229760253449043543335072383227019161511883988974404816938142269440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G002082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G002082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G002082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G002082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((224956867299 : Int) * 1099511627776 - (899827469195 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G002082P07LogUp - q11EdgeS002G002082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (899827469195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (899827469195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (899827469195 : Int) = (1 : Int) * 1099511627776 * (899827469195 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G002082P07LogUp - q11EdgeS002G002082P07LogDown) / q11EdgeS002G002082P07LogDown) = N3.frac (1) (899827469195) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (261872877443265336185847335540883492793356341397434076429533898772199405872060247639947383580656130568102981533286433796429582888421016945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4037756402902619729961664495463321227061450768320347943422785880592942366351405488840935027929229760253449043543335072383227019161511883988974404816938142269440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (310907243023501719207048166150675734483731709160666791643554512805656562209058222640751997150550691539515576352836800573508480475436415067151029170904236954746880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-52484127754427904603820122382660527455295905227994945152301089287141297091164411329507639350129027910383874444292863167868752353483448168 : Int) * 4037756402902619729961664495463321227061450768320347943422785880592942366351405488840935027929229760253449043543335072383227019161511883988974404816938142269440 - (802540510934957477126371219920767063670623689212863056514583203739624309487971274707922655681762673057476813596970411736665073064784375702791772741 : Int) * 261872877443265336185847335540883492793356341397434076429533898772199405872060247639947383580656130568102981533286433796429582888421016945) * (310907243023501719207048166150675734483731709160666791643554512805656562209058222640751997150550691539515576352836800573508480475436415067151029170904236954746880 : Int) = (-62311513975607624694770383597163393907196780060836262807860404017320459859496043672467124146194507560055993082087090656777187309735310468808119556089105732773569 : Int) * 261872877443265336185847335540883492793356341397434076429533898772199405872060247639947383580656130568102981533286433796429582888421016945 * 4037756402902619729961664495463321227061450768320347943422785880592942366351405488840935027929229760253449043543335072383227019161511883988974404816938142269440 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P07LogY) * q11EdgeS002G002082P07LogP6) / ((1 : Rat) - (q11EdgeS002G002082P07LogY ^ 2))))) = N3.frac (-62311513975607624694770383597163393907196780060836262807860404017320459859496043672467124146194507560055993082087090656777187309735310468808119556089105732773569) (310907243023501719207048166150675734483731709160666791643554512805656562209058222640751997150550691539515576352836800573508480475436415067151029170904236954746880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G002082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (310907243023501719207048166150675734483731709160666791643554512805656562209058222640751997150550691539515576352836800573508480475436415067151029170904236954746880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (29650425245618984146790329566066335152028246799532584347110224991384178372293302787852477755599087861968572268756561333990905807059899813380339543428825088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62311513975607624694770383597163393907196780060836262807860404017320459859496043672467124146194507560055993082087090656777187309735310468808119556089105732773569 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 310907243023501719207048166150675734483731709160666791643554512805656562209058222640751997150550691539515576352836800573508480475436415067151029170904236954746880) * (29650425245618984146790329566066335152028246799532584347110224991384178372293302787852477755599087861968572268756561333990905807059899813380339543428825088000000000000000000000 : Int) = (14609619611911613282540128103119943983754459382017801225500182316120250313842514640881528022272271309436311391734485258498467378686526208628547062941172411368654672727625613071 : Int) * 310907243023501719207048166150675734483731709160666791643554512805656562209058222640751997150550691539515576352836800573508480475436415067151029170904236954746880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P07LogY) * q11EdgeS002G002082P07LogP6) / ((1 : Rat) - (q11EdgeS002G002082P07LogY ^ 2))))) + ((q11EdgeS002G002082P07LogK : Rat) * L2.lo)) = N3.frac (14609619611911613282540128103119943983754459382017801225500182316120250313842514640881528022272271309436311391734485258498467378686526208628547062941172411368654672727625613071) (29650425245618984146790329566066335152028246799532584347110224991384178372293302787852477755599087861968572268756561333990905807059899813380339543428825088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (261872877443265336185847335540883492793356341397434076429533898772199405872060247639947383580656130568102981533286433796429582888421016945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4037756402902619729961664495463321227061450768320347943422785880592942366351405488840935027929229760253449043543335072383227019161511883988974404816938142269440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (62181448604700343841409633230135146896746341832133358328710902561131312441811644528150399430110138307903115270567360114701696095087283013430205834180847390949376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-52484127754427904603820122382660527455295905227994945152301089287141297091164411329507639350129027910383874444292863167868752353483448168 : Int) * 4037756402902619729961664495463321227061450768320347943422785880592942366351405488840935027929229760253449043543335072383227019161511883988974404816938142269440 + (802540510934957477126371219920767063670623689212863056514583203739624309487971274707922655681762673057476813596970411736665073064784375702791772741 : Int) * 261872877443265336185847335540883492793356341397434076429533898772199405872060247639947383580656130568102981533286433796429582888421016945) * (62181448604700343841409633230135146896746341832133358328710902561131312441811644528150399430110138307903115270567360114701696095087283013430205834180847390949376 : Int) = (-12462302795096806691217280029137186547865796386606197351944324621323442809224028305761195313977897494216200326087247845496650773265572809511228552446175159954291 : Int) * 261872877443265336185847335540883492793356341397434076429533898772199405872060247639947383580656130568102981533286433796429582888421016945 * 4037756402902619729961664495463321227061450768320347943422785880592942366351405488840935027929229760253449043543335072383227019161511883988974404816938142269440 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P07LogY) * q11EdgeS002G002082P07LogP6) / ((1 : Rat) - (q11EdgeS002G002082P07LogY ^ 2))))) = N3.frac (-12462302795096806691217280029137186547865796386606197351944324621323442809224028305761195313977897494216200326087247845496650773265572809511228552446175159954291) (62181448604700343841409633230135146896746341832133358328710902561131312441811644528150399430110138307903115270567360114701696095087283013430205834180847390949376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (62181448604700343841409633230135146896746341832133358328710902561131312441811644528150399430110138307903115270567360114701696095087283013430205834180847390949376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (899827469195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (310907243023501719207048166150675734483731709160666791643554512805656562209058222640751997150550691539515576352836800573508480475436415067151029170904236954746880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12462302795096806691217280029137186547865796386606197351944324621323442809224028305761195313977897494216200326087247845496650773265572809511228552446175159954291 : Int) * 899827469195 + (1 : Int) * 62181448604700343841409633230135146896746341832133358328710902561131312441811644528150399430110138307903115270567360114701696095087283013430205834180847390949376) * (310907243023501719207048166150675734483731709160666791643554512805656562209058222640751997150550691539515576352836800573508480475436415067151029170904236954746880 : Int) = (-62311513975138514727588764598231880484343714813160916844367657447507588432680150436926717703071879218980490257427781026463178704147419627437812552482548325374271 : Int) * 62181448604700343841409633230135146896746341832133358328710902561131312441811644528150399430110138307903115270567360114701696095087283013430205834180847390949376 * 899827469195 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P07LogY) * q11EdgeS002G002082P07LogP6) / ((1 : Rat) - (q11EdgeS002G002082P07LogY ^ 2))))) + ((q11EdgeS002G002082P07LogUp - q11EdgeS002G002082P07LogDown) / q11EdgeS002G002082P07LogDown)) = N3.frac (-62311513975138514727588764598231880484343714813160916844367657447507588432680150436926717703071879218980490257427781026463178704147419627437812552482548325374271) (310907243023501719207048166150675734483731709160666791643554512805656562209058222640751997150550691539515576352836800573508480475436415067151029170904236954746880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G002082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (310907243023501719207048166150675734483731709160666791643554512805656562209058222640751997150550691539515576352836800573508480475436415067151029170904236954746880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (29650425245618984146790329566066335152028246799532584347110224991384178372293302787852477755599087861968572268756561333990905807059899813380339543428825088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62311513975138514727588764598231880484343714813160916844367657447507588432680150436926717703071879218980490257427781026463178704147419627437812552482548325374271 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 310907243023501719207048166150675734483731709160666791643554512805656562209058222640751997150550691539515576352836800573508480475436415067151029170904236954746880) * (29650425245618984146790329566066335152028246799532584347110224991384178372293302787852477755599087861968572268756561333990905807059899813380339543428825088000000000000000000000 : Int) = (14609619611956351095296907415440177819171264021245288951518752098279439368184731871520610263839090172705760131912580153084412906902003927167195237616350350065177292849667719409 : Int) * 310907243023501719207048166150675734483731709160666791643554512805656562209058222640751997150550691539515576352836800573508480475436415067151029170904236954746880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P07LogY) * q11EdgeS002G002082P07LogP6) / ((1 : Rat) - (q11EdgeS002G002082P07LogY ^ 2))))) + ((q11EdgeS002G002082P07LogUp - q11EdgeS002G002082P07LogDown) / q11EdgeS002G002082P07LogDown)) + ((q11EdgeS002G002082P07LogK : Rat) * L2.hi)) = N3.frac (14609619611956351095296907415440177819171264021245288951518752098279439368184731871520610263839090172705760131912580153084412906902003927167195237616350350065177292849667719409) (29650425245618984146790329566066335152028246799532584347110224991384178372293302787852477755599087861968572268756561333990905807059899813380339543428825088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29650425245618984146790329566066335152028246799532584347110224991384178372293302787852477755599087861968572268756561333990905807059899813380339543428825088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (541761087998 : Int) * 29650425245618984146790329566066335152028246799532584347110224991384178372293302787852477755599087861968572268756561333990905807059899813380339543428825088000000000000000000000 ≤ (14609619611911613282540128103119943983754459382017801225500182316120250313842514640881528022272271309436311391734485258498467378686526208628547062941172411368654672727625613071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11204084995276165403887840744468012478033355114973119619283576552637721392956024545288033310532368922949947660994615670550648034249648485609553004094493409980191711205152260096 rfl
  have hInt115 : (14609619611911613282540128103119943983754459382017801225500182316120250313842514640881528022272271309436311391734485258498467378686526208628547062941172411368654672727625613071 : Int) * 1099511627776 < ((541761087998 : Int)+1) * 29650425245618984146790329566066335152028246799532584347110224991384178372293302787852477755599087861968572268756561333990905807059899813380339543428825088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18446340250342818742902488821598322673994891684559464727826648438746456979337278242564444445066718939018624607761945663440257772810251327770786539334331678019808288794847739903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P07LogY) * q11EdgeS002G002082P07LogP6) / ((1 : Rat) - (q11EdgeS002G002082P07LogY ^ 2))))) + ((q11EdgeS002G002082P07LogK : Rat) * L2.lo))) = N3.frac (541761087998) 1099511627776 := root129_rdn_cert (541761087998 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29650425245618984146790329566066335152028246799532584347110224991384178372293302787852477755599087861968572268756561333990905807059899813380339543428825088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((541761088001 : Int)-1) * 29650425245618984146790329566066335152028246799532584347110224991384178372293302787852477755599087861968572268756561333990905807059899813380339543428825088000000000000000000000 < (14609619611956351095296907415440177819171264021245288951518752098279439368184731871520610263839090172705760131912580153084412906902003927167195237616350350065177292849667719409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1092979831382516778729377372417890475580314313646319710358807665802752865341555157450934822867754802422412808269590262836879208017675362524949355894768955171199828111218704383 rfl
  have hInt119 : (14609619611956351095296907415440177819171264021245288951518752098279439368184731871520610263839090172705760131912580153084412906902003927167195237616350350065177292849667719409 : Int) * 1099511627776 ≤ (541761088001 : Int) * 29650425245618984146790329566066335152028246799532584347110224991384178372293302787852477755599087861968572268756561333990905807059899813380339543428825088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28557445414236467368060952193648444676447932485886264636751417325581425506951747630401542932731333059546159460486971071154026599042224450855390187534056132828800171888781295616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P07LogY) * q11EdgeS002G002082P07LogP6) / ((1 : Rat) - (q11EdgeS002G002082P07LogY ^ 2))))) + ((q11EdgeS002G002082P07LogUp - q11EdgeS002G002082P07LogDown) / q11EdgeS002G002082P07LogDown)) + ((q11EdgeS002G002082P07LogK : Rat) * L2.hi))) = N3.frac (541761088001) 1099511627776 := root129_rup_cert (541761088001 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G002082P07LogPositive.lo = N3.frac (270880543999) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G002082P07LogPositive.hi = N3.frac (541761088001) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (541761087998 : Int) * 549755813888 = (270880543999 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P07LogY) * q11EdgeS002G002082P07LogP6) / ((1 : Rat) - (q11EdgeS002G002082P07LogY ^ 2))))) + ((q11EdgeS002G002082P07LogK : Rat) * L2.lo))) = q11EdgeS002G002082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (541761088001 : Int) * 1099511627776 = (541761088001 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G002082P07LogY * q11EdgeS002G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P07LogY) * q11EdgeS002G002082P07LogP6) / ((1 : Rat) - (q11EdgeS002G002082P07LogY ^ 2))))) + ((q11EdgeS002G002082P07LogUp - q11EdgeS002G002082P07LogDown) / q11EdgeS002G002082P07LogDown)) + ((q11EdgeS002G002082P07LogK : Rat) * L2.hi))) = q11EdgeS002G002082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G002082P07LogValue : QI := ⟨((270880543999 : Rat) / 549755813888), ((541761088001 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G002082P07LogValue_exact : logI q11EdgeS002G002082P07LogArgument = q11EdgeS002G002082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G002082P07LogArgument q11EdgeS002G002082P07LogK q11EdgeS002G002082P07LogPositive q11EdgeS002G002082P07LogValue q11EdgeS002G002082P07LogK_exact q11EdgeS002G002082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P07LogArgument = N3.frac (1031215746797407373449319588036401460249) (630028390532823568360636941958031640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (630028390532823568360636941958031640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630028390532823568360636941958031640624 rfl
  have hInt7 : (0 : Int) * 630028390532823568360636941958031640625 < (1031215746797407373449319588036401460249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1031215746797407373449319588036401460248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G002082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082P07LogPositive.lo = N3.frac (270880543999) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G002082P07LogPositive.hi = N3.frac (541761088001) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G002082P07LogValue.lo = N3.frac (270880543999) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G002082P07LogValue.hi = N3.frac (541761088001) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (270880543999 : Int) * 549755813888 = (270880543999 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G002082P07LogPositive.lo = q11EdgeS002G002082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (541761088001 : Int) * 1099511627776 = (541761088001 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G002082P07LogPositive.hi = q11EdgeS002G002082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G002082P07AtanMagnitude : Rat := ((31907012839914024443 : Rat) / 3627434138750000000)
def q11EdgeS002G002082P07AtanReduced : Rat := ((3627434138750000000 : Rat) / 31907012839914024443)
def q11EdgeS002G002082P07AtanRatio : Rat := ((3627434138750000000 : Rat) / 31907012839914024443)
def q11EdgeS002G002082P07AtanDown : Rat := ((125000921727 : Rat) / 1099511627776)
def q11EdgeS002G002082P07AtanUp : Rat := ((976569701 : Rat) / 8589934592)
def q11EdgeS002G002082P07AtanIndex : Nat := 0
theorem q11EdgeS002G002082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G002082P07AtanArgument = q11EdgeS002G002082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G002082P07AtanArgument = N3.frac (31907012839914024443) (3627434138750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3627434138750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3627434138749999999 rfl
  have hInt5 : (0 : Int) * 3627434138750000000 ≤ (31907012839914024443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31907012839914024443 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G002082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G002082P07AtanMagnitude = N3.frac (31907012839914024443) (3627434138750000000) := rfl
  have hInt8 : (3627434138750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3627434138750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31907012839914024443 : Int) * 3627434138750000000 = (31907012839914024443 : Int) * 3627434138750000000 := rfl
  have hBridge11 : q11EdgeS002G002082P07AtanArgument = q11EdgeS002G002082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G002082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G002082P07AtanMagnitude = q11EdgeS002G002082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G002082P07AtanMagnitude = N3.frac (31907012839914024443) (3627434138750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3627434138750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3627434138749999999 rfl
  have hInt5 : (1 : Int) * 3627434138750000000 < (31907012839914024443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28279578701164024442 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G002082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3627434138750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31907012839914024443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31907012839914024443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3627434138750000000 * (31907012839914024443 : Int) = (3627434138750000000 : Int) * 1 * (31907012839914024443 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G002082P07AtanMagnitude) = N3.frac (3627434138750000000) (31907012839914024443) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G002082P07AtanReduced = N3.frac (3627434138750000000) (31907012839914024443) := rfl
  have hInt14 : (31907012839914024443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (31907012839914024443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3627434138750000000 : Int) * 31907012839914024443 = (3627434138750000000 : Int) * 31907012839914024443 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G002082P07AtanMagnitude) = q11EdgeS002G002082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G002082P07AtanIndex_exact : atIdx q11EdgeS002G002082P07AtanReduced = q11EdgeS002G002082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G002082P07AtanReduced = N3.frac (3627434138750000000) (31907012839914024443) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (31907012839914024443 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31907012839914024442 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3627434138750000000 : Int) * 8 < (1 : Int) * 31907012839914024443 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2887539729914024442 rfl
  have hBridge13 : q11EdgeS002G002082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G002082P07AtanIndex]
theorem q11EdgeS002G002082P07AtanRatio_exact : (q11EdgeS002G002082P07AtanReduced - (q11EdgeS002G002082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G002082P07AtanReduced * ((q11EdgeS002G002082P07AtanIndex : Rat) / 4)) = q11EdgeS002G002082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G002082P07AtanReduced = N3.frac (3627434138750000000) (31907012839914024443) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G002082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G002082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G002082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G002082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (31907012839914024443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31907012839914024443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3627434138750000000 : Int) * 1 - (0 : Int) * 31907012839914024443) * (31907012839914024443 : Int) = (3627434138750000000 : Int) * 31907012839914024443 * 1 := rfl
  have hBridge16 : (q11EdgeS002G002082P07AtanReduced - ((q11EdgeS002G002082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (3627434138750000000) (31907012839914024443) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (31907012839914024443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3627434138750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 31907012839914024443 * 1 := rfl
  have hBridge22 : (q11EdgeS002G002082P07AtanReduced * ((q11EdgeS002G002082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G002082P07AtanReduced * ((q11EdgeS002G002082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31907012839914024443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31907012839914024443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3627434138750000000 : Int) * 1 * (31907012839914024443 : Int) = (3627434138750000000 : Int) * 31907012839914024443 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082P07AtanReduced - ((q11EdgeS002G002082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082P07AtanReduced * ((q11EdgeS002G002082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3627434138750000000) (31907012839914024443) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G002082P07AtanRatio = N3.frac (3627434138750000000) (31907012839914024443) := rfl
  have hInt35 : (31907012839914024443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (31907012839914024443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3627434138750000000 : Int) * 31907012839914024443 = (3627434138750000000 : Int) * 31907012839914024443 := rfl
  have hBridge38 : ((q11EdgeS002G002082P07AtanReduced - ((q11EdgeS002G002082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082P07AtanReduced * ((q11EdgeS002G002082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G002082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G002082P07AtanDown_exact : rdn q11EdgeS002G002082P07AtanRatio = q11EdgeS002G002082P07AtanDown := by
  have hBridge1 : q11EdgeS002G002082P07AtanRatio = N3.frac (3627434138750000000) (31907012839914024443) := rfl
  have hInt2 : 0 < (31907012839914024443 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (125000921727 : Int) * 31907012839914024443 ≤ (3627434138750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2768187110992226939 rfl
  have hInt4 : (3627434138750000000 : Int) * 1099511627776 < ((125000921727 : Int)+1) * 31907012839914024443 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29138825728921797503 rfl
  have hBridge5 : (rdn q11EdgeS002G002082P07AtanRatio) = N3.frac (125000921727) 1099511627776 := root129_rdn_cert (125000921727 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082P07AtanDown = N3.frac (125000921727) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125000921727 : Int) * 1099511627776 = (125000921727 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G002082P07AtanRatio) = q11EdgeS002G002082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G002082P07AtanUp_exact : rup q11EdgeS002G002082P07AtanRatio = q11EdgeS002G002082P07AtanUp := by
  have hBridge1 : q11EdgeS002G002082P07AtanRatio = N3.frac (3627434138750000000) (31907012839914024443) := rfl
  have hInt2 : 0 < (31907012839914024443 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((125000921728 : Int)-1) * 31907012839914024443 < (3627434138750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2768187110992226938 rfl
  have hInt4 : (3627434138750000000 : Int) * 1099511627776 ≤ (125000921728 : Int) * 31907012839914024443 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29138825728921797504 rfl
  have hBridge5 : (rup q11EdgeS002G002082P07AtanRatio) = N3.frac (125000921728) 1099511627776 := root129_rup_cert (125000921728 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082P07AtanUp = N3.frac (976569701) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125000921728 : Int) * 8589934592 = (976569701 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G002082P07AtanRatio) = q11EdgeS002G002082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G002082P07AtanH0 : Rat := ((89992359357141082239513378210313970777899092076696884184246954814145958230162054926937197219847706931400076110973277022647 : Rat) / (35 * 2 ^ 400))
def q11EdgeS002G002082P07AtanH1 : Rat := ((74185090114495359133194237008917480977088263043190681020071237312427278465597909609992167422601691 : Rat) / (105 * 2 ^ 320))
def q11EdgeS002G002082P07AtanH2 : Rat := ((12254883647197964874623753559310087582805625673967043792704781715430543287 : Rat) / (35 * 2 ^ 240))
def q11EdgeS002G002082P07AtanH3 : Rat := ((1446964980623558350229087643249199987816586608501 : Rat) / (7 * 2 ^ 160))
def q11EdgeS002G002082P07AtanH4 : Rat := ((1196141540169774972345925 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G002082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082P07AtanP1 : Rat := ((15625230432599580662529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G002082P07AtanP2 : Rat := ((244147826071836078653533202735934714584675841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G002082P07AtanP3 : Rat := ((3814866041990682429603899119298523554236822203255163771817480261889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G002082P07AtanP4 : Rat := ((59608160975603520868410699529908033969320685187656700150141705132374055999934787049057281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G002082P07AtanP5 : Rat := ((931391250907294844489325571817033871190133932419030236039572581115769545553955820757461151192043685366851323649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G002082P07AtanP6 : Rat := ((14553202918333655198204027339129375031113287717845476769021718911295200999535856486655941347990228596519262977285603625416108025848321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G002082P07AtanH6_exact : hsum (-q11EdgeS002G002082P07AtanDown ^ 2) 6 0 = q11EdgeS002G002082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G002082P07AtanDown = N3.frac (125000921727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125000921727 : Int) * (125000921727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15625230432599580662529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P07AtanDown ^ 2) = (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) := pow_two q11EdgeS002G002082P07AtanDown
  have hBridge8 : (q11EdgeS002G002082P07AtanDown ^ 2) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P07AtanDown ^ 2)) = N3.frac (-15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G002082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G002082P07AtanH5_exact : hsum (-q11EdgeS002G002082P07AtanDown ^ 2) 5 1 = q11EdgeS002G002082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G002082P07AtanDown = N3.frac (125000921727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125000921727 : Int) * (125000921727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15625230432599580662529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P07AtanDown ^ 2) = (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) := pow_two q11EdgeS002G002082P07AtanDown
  have hBridge8 : (q11EdgeS002G002082P07AtanDown ^ 2) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P07AtanDown ^ 2)) = N3.frac (-15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15625230432599580662529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P07AtanDown ^ 2)) * q11EdgeS002G002082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082P07AtanDown ^ 2)) * q11EdgeS002G002082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082P07AtanDown ^ 2)) * q11EdgeS002G002082P07AtanH6)) = q11EdgeS002G002082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P07AtanDown ^ 2) 5 0 q11EdgeS002G002082P07AtanH6 q11EdgeS002G002082P07AtanH5 q11EdgeS002G002082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_69aafab6150fbb7a : q11EdgeS002G002082P07AtanH4 = N3.frac (1196141540169774972345925) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G002082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P07AtanH4_exact : hsum (-q11EdgeS002G002082P07AtanDown ^ 2) 4 2 = q11EdgeS002G002082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G002082P07AtanDown = N3.frac (125000921727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125000921727 : Int) * (125000921727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15625230432599580662529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P07AtanDown ^ 2) = (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) := pow_two q11EdgeS002G002082P07AtanDown
  have hBridge8 : (q11EdgeS002G002082P07AtanDown ^ 2) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P07AtanDown ^ 2)) = N3.frac (-15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P07AtanH4 = N3.frac (1196141540169774972345925) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_69aafab6150fbb7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-15625230432599580662529 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1420475493872689151139 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P07AtanDown ^ 2)) * q11EdgeS002G002082P07AtanH5) = N3.frac (-1420475493872689151139) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1420475493872689151139 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1196141540169774972345925 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082P07AtanDown ^ 2)) * q11EdgeS002G002082P07AtanH5)) = N3.frac (1196141540169774972345925) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1196141540169774972345925 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1196141540169774972345925 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082P07AtanDown ^ 2)) * q11EdgeS002G002082P07AtanH5)) = q11EdgeS002G002082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P07AtanDown ^ 2) 4 1 q11EdgeS002G002082P07AtanH5 q11EdgeS002G002082P07AtanH4 q11EdgeS002G002082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_10e35dea83bc2215 : q11EdgeS002G002082P07AtanH3 = N3.frac (1446964980623558350229087643249199987816586608501) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G002082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P07AtanH3_exact : hsum (-q11EdgeS002G002082P07AtanDown ^ 2) 3 3 = q11EdgeS002G002082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G002082P07AtanDown = N3.frac (125000921727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125000921727 : Int) * (125000921727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15625230432599580662529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P07AtanDown ^ 2) = (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) := pow_two q11EdgeS002G002082P07AtanDown
  have hBridge8 : (q11EdgeS002G002082P07AtanDown ^ 2) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P07AtanDown ^ 2)) = N3.frac (-15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P07AtanH3 = N3.frac (1446964980623558350229087643249199987816586608501) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_10e35dea83bc2215
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P07AtanH4 = N3.frac (1196141540169774972345925) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_69aafab6150fbb7a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-15625230432599580662529 : Int) * (1196141540169774972345925 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-2076665243906366853513884209583290262763704925 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P07AtanDown ^ 2)) * q11EdgeS002G002082P07AtanH4) = N3.frac (-2076665243906366853513884209583290262763704925) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-2076665243906366853513884209583290262763704925 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1446964980623558350229087643249199987816586608501 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082P07AtanDown ^ 2)) * q11EdgeS002G002082P07AtanH4)) = N3.frac (1446964980623558350229087643249199987816586608501) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1446964980623558350229087643249199987816586608501 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1446964980623558350229087643249199987816586608501 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082P07AtanDown ^ 2)) * q11EdgeS002G002082P07AtanH4)) = q11EdgeS002G002082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P07AtanDown ^ 2) 3 2 q11EdgeS002G002082P07AtanH4 q11EdgeS002G002082P07AtanH3 q11EdgeS002G002082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8bc595416c2a8da6 : q11EdgeS002G002082P07AtanH2 = N3.frac (12254883647197964874623753559310087582805625673967043792704781715430543287) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G002082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P07AtanH2_exact : hsum (-q11EdgeS002G002082P07AtanDown ^ 2) 2 4 = q11EdgeS002G002082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G002082P07AtanDown = N3.frac (125000921727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125000921727 : Int) * (125000921727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15625230432599580662529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P07AtanDown ^ 2) = (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) := pow_two q11EdgeS002G002082P07AtanDown
  have hBridge8 : (q11EdgeS002G002082P07AtanDown ^ 2) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P07AtanDown ^ 2)) = N3.frac (-15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P07AtanH2 = N3.frac (12254883647197964874623753559310087582805625673967043792704781715430543287) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8bc595416c2a8da6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P07AtanH3 = N3.frac (1446964980623558350229087643249199987816586608501) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_10e35dea83bc2215
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-15625230432599580662529 : Int) * (1446964980623558350229087643249199987816586608501 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-22609161250145086491865789178068405597352320832457782829292338723559029 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P07AtanDown ^ 2)) * q11EdgeS002G002082P07AtanH3) = N3.frac (-22609161250145086491865789178068405597352320832457782829292338723559029) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-22609161250145086491865789178068405597352320832457782829292338723559029 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12254883647197964874623753559310087582805625673967043792704781715430543287 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082P07AtanDown ^ 2)) * q11EdgeS002G002082P07AtanH3)) = N3.frac (12254883647197964874623753559310087582805625673967043792704781715430543287) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12254883647197964874623753559310087582805625673967043792704781715430543287 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12254883647197964874623753559310087582805625673967043792704781715430543287 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082P07AtanDown ^ 2)) * q11EdgeS002G002082P07AtanH3)) = q11EdgeS002G002082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P07AtanDown ^ 2) 2 3 q11EdgeS002G002082P07AtanH3 q11EdgeS002G002082P07AtanH2 q11EdgeS002G002082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2e31d3bd0bada6e6 : q11EdgeS002G002082P07AtanH1 = N3.frac (74185090114495359133194237008917480977088263043190681020071237312427278465597909609992167422601691) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G002082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P07AtanH1_exact : hsum (-q11EdgeS002G002082P07AtanDown ^ 2) 1 5 = q11EdgeS002G002082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G002082P07AtanDown = N3.frac (125000921727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125000921727 : Int) * (125000921727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15625230432599580662529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P07AtanDown ^ 2) = (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) := pow_two q11EdgeS002G002082P07AtanDown
  have hBridge8 : (q11EdgeS002G002082P07AtanDown ^ 2) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P07AtanDown ^ 2)) = N3.frac (-15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P07AtanH1 = N3.frac (74185090114495359133194237008917480977088263043190681020071237312427278465597909609992167422601691) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e31d3bd0bada6e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P07AtanH2 = N3.frac (12254883647197964874623753559310087582805625673967043792704781715430543287) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8bc595416c2a8da6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-15625230432599580662529 : Int) * (12254883647197964874623753559310087582805625673967043792704781715430543287 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-191485380912164583543840902338947678002131746430721976025072987116803978908169880270501873392823 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P07AtanDown ^ 2)) * q11EdgeS002G002082P07AtanH2) = N3.frac (-191485380912164583543840902338947678002131746430721976025072987116803978908169880270501873392823) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-191485380912164583543840902338947678002131746430721976025072987116803978908169880270501873392823 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74185090114495359133194237008917480977088263043190681020071237312427278465597909609992167422601691 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082P07AtanDown ^ 2)) * q11EdgeS002G002082P07AtanH2)) = N3.frac (74185090114495359133194237008917480977088263043190681020071237312427278465597909609992167422601691) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74185090114495359133194237008917480977088263043190681020071237312427278465597909609992167422601691 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74185090114495359133194237008917480977088263043190681020071237312427278465597909609992167422601691 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082P07AtanDown ^ 2)) * q11EdgeS002G002082P07AtanH2)) = q11EdgeS002G002082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P07AtanDown ^ 2) 1 4 q11EdgeS002G002082P07AtanH2 q11EdgeS002G002082P07AtanH1 q11EdgeS002G002082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_164529e6398b3b1c : q11EdgeS002G002082P07AtanH0 = N3.frac (89992359357141082239513378210313970777899092076696884184246954814145958230162054926937197219847706931400076110973277022647) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G002082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P07AtanH0_exact : hsum (-q11EdgeS002G002082P07AtanDown ^ 2) 0 6 = q11EdgeS002G002082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G002082P07AtanDown = N3.frac (125000921727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125000921727 : Int) * (125000921727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15625230432599580662529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P07AtanDown ^ 2) = (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) := pow_two q11EdgeS002G002082P07AtanDown
  have hBridge8 : (q11EdgeS002G002082P07AtanDown ^ 2) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P07AtanDown ^ 2)) = N3.frac (-15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P07AtanH0 = N3.frac (89992359357141082239513378210313970777899092076696884184246954814145958230162054926937197219847706931400076110973277022647) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_164529e6398b3b1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P07AtanH1 = N3.frac (74185090114495359133194237008917480977088263043190681020071237312427278465597909609992167422601691) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e31d3bd0bada6e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-15625230432599580662529 : Int) * (74185090114495359133194237008917480977088263043190681020071237312427278465597909609992167422601691 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-386386375900718398443792809791444823640610672325938764826122664776708540427386885100390144957117168856534908072885245513 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P07AtanDown ^ 2)) * q11EdgeS002G002082P07AtanH1) = N3.frac (-386386375900718398443792809791444823640610672325938764826122664776708540427386885100390144957117168856534908072885245513) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-386386375900718398443792809791444823640610672325938764826122664776708540427386885100390144957117168856534908072885245513 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (89992359357141082239513378210313970777899092076696884184246954814145958230162054926937197219847706931400076110973277022647 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082P07AtanDown ^ 2)) * q11EdgeS002G002082P07AtanH1)) = N3.frac (89992359357141082239513378210313970777899092076696884184246954814145958230162054926937197219847706931400076110973277022647) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (89992359357141082239513378210313970777899092076696884184246954814145958230162054926937197219847706931400076110973277022647 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (89992359357141082239513378210313970777899092076696884184246954814145958230162054926937197219847706931400076110973277022647 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082P07AtanDown ^ 2)) * q11EdgeS002G002082P07AtanH1)) = q11EdgeS002G002082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P07AtanDown ^ 2) 0 5 q11EdgeS002G002082P07AtanH1 q11EdgeS002G002082P07AtanH0 q11EdgeS002G002082P07AtanH1_exact hBridge33
theorem q11EdgeS002G002082P07AtanP0_exact : (q11EdgeS002G002082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G002082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G002082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_08c42581363cfc82 : q11EdgeS002G002082P07AtanP1 = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G002082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P07AtanP1_exact : (q11EdgeS002G002082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G002082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G002082P07AtanP1 = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_08c42581363cfc82
  have hBridge2 : q11EdgeS002G002082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082P07AtanDown = N3.frac (125000921727) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125000921727 : Int) * (125000921727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15625230432599580662529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P07AtanDown ^ 2) = (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) := pow_two q11EdgeS002G002082P07AtanDown
  have hBridge10 : (q11EdgeS002G002082P07AtanDown ^ 2) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15625230432599580662529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15625230432599580662529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P07AtanP0 * (q11EdgeS002G002082P07AtanDown ^ 2)) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15625230432599580662529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15625230432599580662529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P07AtanP0 * (q11EdgeS002G002082P07AtanDown ^ 2)) = q11EdgeS002G002082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P07AtanDown ^ 2) 0 q11EdgeS002G002082P07AtanP0 q11EdgeS002G002082P07AtanP1 q11EdgeS002G002082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b4b0fed8b3c9c0b6 : q11EdgeS002G002082P07AtanP2 = N3.frac (244147826071836078653533202735934714584675841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G002082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P07AtanP2_exact : (q11EdgeS002G002082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G002082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G002082P07AtanP2 = N3.frac (244147826071836078653533202735934714584675841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b4b0fed8b3c9c0b6
  have hBridge2 : q11EdgeS002G002082P07AtanP1 = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_08c42581363cfc82
  have hBridge3 : q11EdgeS002G002082P07AtanDown = N3.frac (125000921727) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125000921727 : Int) * (125000921727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15625230432599580662529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P07AtanDown ^ 2) = (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) := pow_two q11EdgeS002G002082P07AtanDown
  have hBridge10 : (q11EdgeS002G002082P07AtanDown ^ 2) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15625230432599580662529 : Int) * (15625230432599580662529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (244147826071836078653533202735934714584675841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P07AtanP1 * (q11EdgeS002G002082P07AtanDown ^ 2)) = N3.frac (244147826071836078653533202735934714584675841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (244147826071836078653533202735934714584675841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (244147826071836078653533202735934714584675841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P07AtanP1 * (q11EdgeS002G002082P07AtanDown ^ 2)) = q11EdgeS002G002082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P07AtanDown ^ 2) 1 q11EdgeS002G002082P07AtanP1 q11EdgeS002G002082P07AtanP2 q11EdgeS002G002082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_57a13673254ad6a8 : q11EdgeS002G002082P07AtanP3 = N3.frac (3814866041990682429603899119298523554236822203255163771817480261889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G002082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P07AtanP3_exact : (q11EdgeS002G002082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G002082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G002082P07AtanP3 = N3.frac (3814866041990682429603899119298523554236822203255163771817480261889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_57a13673254ad6a8
  have hBridge2 : q11EdgeS002G002082P07AtanP2 = N3.frac (244147826071836078653533202735934714584675841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b4b0fed8b3c9c0b6
  have hBridge3 : q11EdgeS002G002082P07AtanDown = N3.frac (125000921727) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125000921727 : Int) * (125000921727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15625230432599580662529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P07AtanDown ^ 2) = (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) := pow_two q11EdgeS002G002082P07AtanDown
  have hBridge10 : (q11EdgeS002G002082P07AtanDown ^ 2) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (244147826071836078653533202735934714584675841 : Int) * (15625230432599580662529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3814866041990682429603899119298523554236822203255163771817480261889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P07AtanP2 * (q11EdgeS002G002082P07AtanDown ^ 2)) = N3.frac (3814866041990682429603899119298523554236822203255163771817480261889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3814866041990682429603899119298523554236822203255163771817480261889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3814866041990682429603899119298523554236822203255163771817480261889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P07AtanP2 * (q11EdgeS002G002082P07AtanDown ^ 2)) = q11EdgeS002G002082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P07AtanDown ^ 2) 2 q11EdgeS002G002082P07AtanP2 q11EdgeS002G002082P07AtanP3 q11EdgeS002G002082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b9eddc934ebbb805 : q11EdgeS002G002082P07AtanP4 = N3.frac (59608160975603520868410699529908033969320685187656700150141705132374055999934787049057281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G002082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P07AtanP4_exact : (q11EdgeS002G002082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G002082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G002082P07AtanP4 = N3.frac (59608160975603520868410699529908033969320685187656700150141705132374055999934787049057281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b9eddc934ebbb805
  have hBridge2 : q11EdgeS002G002082P07AtanP3 = N3.frac (3814866041990682429603899119298523554236822203255163771817480261889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_57a13673254ad6a8
  have hBridge3 : q11EdgeS002G002082P07AtanDown = N3.frac (125000921727) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125000921727 : Int) * (125000921727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15625230432599580662529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P07AtanDown ^ 2) = (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) := pow_two q11EdgeS002G002082P07AtanDown
  have hBridge10 : (q11EdgeS002G002082P07AtanDown ^ 2) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3814866041990682429603899119298523554236822203255163771817480261889 : Int) * (15625230432599580662529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (59608160975603520868410699529908033969320685187656700150141705132374055999934787049057281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P07AtanP3 * (q11EdgeS002G002082P07AtanDown ^ 2)) = N3.frac (59608160975603520868410699529908033969320685187656700150141705132374055999934787049057281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59608160975603520868410699529908033969320685187656700150141705132374055999934787049057281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (59608160975603520868410699529908033969320685187656700150141705132374055999934787049057281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P07AtanP3 * (q11EdgeS002G002082P07AtanDown ^ 2)) = q11EdgeS002G002082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P07AtanDown ^ 2) 3 q11EdgeS002G002082P07AtanP3 q11EdgeS002G002082P07AtanP4 q11EdgeS002G002082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_87fd03d20b8002f7 : q11EdgeS002G002082P07AtanP5 = N3.frac (931391250907294844489325571817033871190133932419030236039572581115769545553955820757461151192043685366851323649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G002082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P07AtanP5_exact : (q11EdgeS002G002082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G002082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G002082P07AtanP5 = N3.frac (931391250907294844489325571817033871190133932419030236039572581115769545553955820757461151192043685366851323649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87fd03d20b8002f7
  have hBridge2 : q11EdgeS002G002082P07AtanP4 = N3.frac (59608160975603520868410699529908033969320685187656700150141705132374055999934787049057281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b9eddc934ebbb805
  have hBridge3 : q11EdgeS002G002082P07AtanDown = N3.frac (125000921727) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125000921727 : Int) * (125000921727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15625230432599580662529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P07AtanDown ^ 2) = (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) := pow_two q11EdgeS002G002082P07AtanDown
  have hBridge10 : (q11EdgeS002G002082P07AtanDown ^ 2) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59608160975603520868410699529908033969320685187656700150141705132374055999934787049057281 : Int) * (15625230432599580662529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (931391250907294844489325571817033871190133932419030236039572581115769545553955820757461151192043685366851323649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P07AtanP4 * (q11EdgeS002G002082P07AtanDown ^ 2)) = N3.frac (931391250907294844489325571817033871190133932419030236039572581115769545553955820757461151192043685366851323649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (931391250907294844489325571817033871190133932419030236039572581115769545553955820757461151192043685366851323649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (931391250907294844489325571817033871190133932419030236039572581115769545553955820757461151192043685366851323649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P07AtanP4 * (q11EdgeS002G002082P07AtanDown ^ 2)) = q11EdgeS002G002082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P07AtanDown ^ 2) 4 q11EdgeS002G002082P07AtanP4 q11EdgeS002G002082P07AtanP5 q11EdgeS002G002082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2b3586f993b5a053 : q11EdgeS002G002082P07AtanP6 = N3.frac (14553202918333655198204027339129375031113287717845476769021718911295200999535856486655941347990228596519262977285603625416108025848321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G002082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P07AtanP6_exact : (q11EdgeS002G002082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G002082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G002082P07AtanP6 = N3.frac (14553202918333655198204027339129375031113287717845476769021718911295200999535856486655941347990228596519262977285603625416108025848321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2b3586f993b5a053
  have hBridge2 : q11EdgeS002G002082P07AtanP5 = N3.frac (931391250907294844489325571817033871190133932419030236039572581115769545553955820757461151192043685366851323649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87fd03d20b8002f7
  have hBridge3 : q11EdgeS002G002082P07AtanDown = N3.frac (125000921727) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125000921727 : Int) * (125000921727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15625230432599580662529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P07AtanDown ^ 2) = (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanDown) := pow_two q11EdgeS002G002082P07AtanDown
  have hBridge10 : (q11EdgeS002G002082P07AtanDown ^ 2) = N3.frac (15625230432599580662529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (931391250907294844489325571817033871190133932419030236039572581115769545553955820757461151192043685366851323649 : Int) * (15625230432599580662529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14553202918333655198204027339129375031113287717845476769021718911295200999535856486655941347990228596519262977285603625416108025848321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P07AtanP5 * (q11EdgeS002G002082P07AtanDown ^ 2)) = N3.frac (14553202918333655198204027339129375031113287717845476769021718911295200999535856486655941347990228596519262977285603625416108025848321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14553202918333655198204027339129375031113287717845476769021718911295200999535856486655941347990228596519262977285603625416108025848321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14553202918333655198204027339129375031113287717845476769021718911295200999535856486655941347990228596519262977285603625416108025848321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P07AtanP5 * (q11EdgeS002G002082P07AtanDown ^ 2)) = q11EdgeS002G002082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P07AtanDown ^ 2) 5 q11EdgeS002G002082P07AtanP5 q11EdgeS002G002082P07AtanP6 q11EdgeS002G002082P07AtanP5_exact hBridge19
def q11EdgeS002G002082P07AtanSeries : QI := ⟨((176791694661440230834643865638285159798911810346709293663622150342008517979492024559725049110809769828452559398404204078327171606061741408746544939114872651427 : Rat) / (455 * 2 ^ 520)), ((176791694662987967889558666228032822118935328552306249237272874518837418048201135196231402431165796023455822305630729233912410089718491281980704081555910607197 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G002082P07AtanShifted : QI := ⟨((176791694661440230834643865638285159798911810346709293663622150342008517979492024559725049110809769828452559398404204078327171606061741408746544939114872651427 : Rat) / (455 * 2 ^ 520)), ((176791694662987967889558666228032822118935328552306249237272874518837418048201135196231402431165796023455822305630729233912410089718491281980704081555910607197 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G002082P07AtanPositive : QI := ⟨((43418618510657827101306153800800714807598570986725878387826356566528504817440893157117112874785944811195375459212063465520237720261566042624560798103341437173994706265718743 : Rat) / (8678436279296875 * 2 ^ 520)), ((43418618510687347843011542974845251986988818910854449714240363883704215685740288009208518909092868867330413348663642172488009499090464650817984744556258834446234447728066601 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS002G002082P07AtanValue : QI := ⟨((50082572101 : Rat) / 34359738368), ((801321153617 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_985d2bf2b406ab2e : q11EdgeS002G002082P07AtanSeries.lo = N3.frac (176791694661440230834643865638285159798911810346709293663622150342008517979492024559725049110809769828452559398404204078327171606061741408746544939114872651427) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd40e6f6723e2f8d : q11EdgeS002G002082P07AtanSeries.hi = N3.frac (176791694662987967889558666228032822118935328552306249237272874518837418048201135196231402431165796023455822305630729233912410089718491281980704081555910607197) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P07AtanSeries_exact : atser q11EdgeS002G002082P07AtanRatio = q11EdgeS002G002082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G002082P07AtanRatio q11EdgeS002G002082P07AtanDown q11EdgeS002G002082P07AtanUp q11EdgeS002G002082P07AtanH0 q11EdgeS002G002082P07AtanP6 q11EdgeS002G002082P07AtanSeries
    q11EdgeS002G002082P07AtanDown_exact q11EdgeS002G002082P07AtanUp_exact q11EdgeS002G002082P07AtanH0_exact q11EdgeS002G002082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P07AtanDown = N3.frac (125000921727) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G002082P07AtanUp = N3.frac (976569701) (8589934592) := rfl
  have hBridge6 : q11EdgeS002G002082P07AtanH0 = N3.frac (89992359357141082239513378210313970777899092076696884184246954814145958230162054926937197219847706931400076110973277022647) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_164529e6398b3b1c
  have hBridge7 : q11EdgeS002G002082P07AtanP6 = N3.frac (14553202918333655198204027339129375031113287717845476769021718911295200999535856486655941347990228596519262977285603625416108025848321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2b3586f993b5a053
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (125000921727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125000921727 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G002082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (125000921727 : Int) * (89992359357141082239513378210313970777899092076696884184246954814145958230162054926937197219847706931400076110973277022647 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (11249127868030048459517481656236804005302729710183553100619837845161164757081898478447551293522945224992376272469613166896585253351369 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanH0) = N3.frac (11249127868030048459517481656236804005302729710183553100619837845161164757081898478447551293522945224992376272469613166896585253351369) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (125000921727 : Int) * (14553202918333655198204027339129375031113287717845476769021718911295200999535856486655941347990228596519262977285603625416108025848321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1819163778871773206700508292394679092590620267688032902685480743993807076333713760018384544419629433554341456071406717704586347144042466095370367 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanP6) = N3.frac (1819163778871773206700508292394679092590620267688032902685480743993807076333713760018384544419629433554341456071406717704586347144042466095370367) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1819163778871773206700508292394679092590620267688032902685480743993807076333713760018384544419629433554341456071406717704586347144042466095370367 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1819163778871773206700508292394679092590620267688032902685480743993807076333713760018384544419629433554341456071406717704586347144042466095370367 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanP6) / (13 : Rat)) = N3.frac (1819163778871773206700508292394679092590620267688032902685480743993807076333713760018384544419629433554341456071406717704586347144042466095370367) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((11249127868030048459517481656236804005302729710183553100619837845161164757081898478447551293522945224992376272469613166896585253351369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1819163778871773206700508292394679092590620267688032902685480743993807076333713760018384544419629433554341456071406717704586347144042466095370367 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (176791694661440230834643865638285159798911810346709293663622150342008517979492024559725049110809769828452559398404204078327171606061741408746544939114872651427 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanH0) - ((q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanP6) / (13 : Rat))) = N3.frac (176791694661440230834643865638285159798911810346709293663622150342008517979492024559725049110809769828452559398404204078327171606061741408746544939114872651427) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((11249127868030048459517481656236804005302729710183553100619837845161164757081898478447551293522945224992376272469613166896585253351369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1819163778871773206700508292394679092590620267688032902685480743993807076333713760018384544419629433554341456071406717704586347144042466095370367 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (176791694661567572299164889762754195379379437883190637082360312645196501631571591055068409074011056746561933458753007980252170076301062453046627911741548577117 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanH0) + ((q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanP6) / (13 : Rat))) = N3.frac (176791694661567572299164889762754195379379437883190637082360312645196501631571591055068409074011056746561933458753007980252170076301062453046627911741548577117) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((976569701 : Int) * 1099511627776 - (125000921727 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G002082P07AtanUp - q11EdgeS002G002082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((176791694661567572299164889762754195379379437883190637082360312645196501631571591055068409074011056746561933458753007980252170076301062453046627911741548577117 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (176791694662987967889558666228032822118935328552306249237272874518837418048201135196231402431165796023455822305630729233912410089718491281980704081555910607197 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanH0) + ((q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G002082P07AtanUp - q11EdgeS002G002082P07AtanDown)) = N3.frac (176791694662987967889558666228032822118935328552306249237272874518837418048201135196231402431165796023455822305630729233912410089718491281980704081555910607197) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G002082P07AtanSeries.lo = N3.frac (176791694661440230834643865638285159798911810346709293663622150342008517979492024559725049110809769828452559398404204078327171606061741408746544939114872651427) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_985d2bf2b406ab2e
  have hBridge52 : q11EdgeS002G002082P07AtanSeries.hi = N3.frac (176791694662987967889558666228032822118935328552306249237272874518837418048201135196231402431165796023455822305630729233912410089718491281980704081555910607197) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd40e6f6723e2f8d
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (176791694661440230834643865638285159798911810346709293663622150342008517979492024559725049110809769828452559398404204078327171606061741408746544939114872651427 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (176791694661440230834643865638285159798911810346709293663622150342008517979492024559725049110809769828452559398404204078327171606061741408746544939114872651427 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanH0) - ((q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanP6) / (13 : Rat))) = q11EdgeS002G002082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (176791694662987967889558666228032822118935328552306249237272874518837418048201135196231402431165796023455822305630729233912410089718491281980704081555910607197 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (176791694662987967889558666228032822118935328552306249237272874518837418048201135196231402431165796023455822305630729233912410089718491281980704081555910607197 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanH0) + ((q11EdgeS002G002082P07AtanDown * q11EdgeS002G002082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G002082P07AtanUp - q11EdgeS002G002082P07AtanDown)) = q11EdgeS002G002082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f56c9221610d23fc : q11EdgeS002G002082P07AtanShifted.lo = N3.frac (176791694661440230834643865638285159798911810346709293663622150342008517979492024559725049110809769828452559398404204078327171606061741408746544939114872651427) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d27661b6f4d67a74 : q11EdgeS002G002082P07AtanShifted.hi = N3.frac (176791694662987967889558666228032822118935328552306249237272874518837418048201135196231402431165796023455822305630729233912410089718491281980704081555910607197) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P07AtanShifted_exact : atanS q11EdgeS002G002082P07AtanReduced = q11EdgeS002G002082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G002082P07AtanReduced q11EdgeS002G002082P07AtanRatio q11EdgeS002G002082P07AtanIndex q11EdgeS002G002082P07AtanSeries q11EdgeS002G002082P07AtanShifted
    q11EdgeS002G002082P07AtanIndex_exact q11EdgeS002G002082P07AtanRatio_exact q11EdgeS002G002082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P07AtanSeries.lo = N3.frac (176791694661440230834643865638285159798911810346709293663622150342008517979492024559725049110809769828452559398404204078327171606061741408746544939114872651427) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_985d2bf2b406ab2e
  have hBridge5 : q11EdgeS002G002082P07AtanSeries.hi = N3.frac (176791694662987967889558666228032822118935328552306249237272874518837418048201135196231402431165796023455822305630729233912410089718491281980704081555910607197) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd40e6f6723e2f8d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (176791694661440230834643865638285159798911810346709293663622150342008517979492024559725049110809769828452559398404204078327171606061741408746544939114872651427 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (176791694661440230834643865638285159798911810346709293663622150342008517979492024559725049110809769828452559398404204078327171606061741408746544939114872651427 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G002082P07AtanSeries.lo) = N3.frac (176791694661440230834643865638285159798911810346709293663622150342008517979492024559725049110809769828452559398404204078327171606061741408746544939114872651427) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (176791694662987967889558666228032822118935328552306249237272874518837418048201135196231402431165796023455822305630729233912410089718491281980704081555910607197 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (176791694662987967889558666228032822118935328552306249237272874518837418048201135196231402431165796023455822305630729233912410089718491281980704081555910607197 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G002082P07AtanSeries.hi) = N3.frac (176791694662987967889558666228032822118935328552306249237272874518837418048201135196231402431165796023455822305630729233912410089718491281980704081555910607197) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G002082P07AtanShifted.lo = N3.frac (176791694661440230834643865638285159798911810346709293663622150342008517979492024559725049110809769828452559398404204078327171606061741408746544939114872651427) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f56c9221610d23fc
  have hBridge17 : q11EdgeS002G002082P07AtanShifted.hi = N3.frac (176791694662987967889558666228032822118935328552306249237272874518837418048201135196231402431165796023455822305630729233912410089718491281980704081555910607197) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d27661b6f4d67a74
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (176791694661440230834643865638285159798911810346709293663622150342008517979492024559725049110809769828452559398404204078327171606061741408746544939114872651427 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (176791694661440230834643865638285159798911810346709293663622150342008517979492024559725049110809769828452559398404204078327171606061741408746544939114872651427 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G002082P07AtanSeries.lo) = q11EdgeS002G002082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (176791694662987967889558666228032822118935328552306249237272874518837418048201135196231402431165796023455822305630729233912410089718491281980704081555910607197 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (176791694662987967889558666228032822118935328552306249237272874518837418048201135196231402431165796023455822305630729233912410089718491281980704081555910607197 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G002082P07AtanSeries.hi) = q11EdgeS002G002082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G002082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_85e30e91919196a1 : q11EdgeS002G002082P07AtanPositive.lo = N3.frac (43418618510657827101306153800800714807598570986725878387826356566528504817440893157117112874785944811195375459212063465520237720261566042624560798103341437173994706265718743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ff236bddbb3d9eb : q11EdgeS002G002082P07AtanPositive.hi = N3.frac (43418618510687347843011542974845251986988818910854449714240363883704215685740288009208518909092868867330413348663642172488009499090464650817984744556258834446234447728066601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P07AtanPositive_exact : atanP q11EdgeS002G002082P07AtanMagnitude = q11EdgeS002G002082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G002082P07AtanMagnitude q11EdgeS002G002082P07AtanReduced q11EdgeS002G002082P07AtanShifted q11EdgeS002G002082P07AtanPositive
    q11EdgeS002G002082P07AtanReduced_exact q11EdgeS002G002082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P07AtanMagnitude = N3.frac (31907012839914024443) (3627434138750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3627434138750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3627434138749999999 rfl
  have hInt7 : (1 : Int) * 3627434138750000000 < (31907012839914024443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28279578701164024442 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G002082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G002082P07AtanShifted.lo = N3.frac (176791694661440230834643865638285159798911810346709293663622150342008517979492024559725049110809769828452559398404204078327171606061741408746544939114872651427) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f56c9221610d23fc
  have hBridge24 : q11EdgeS002G002082P07AtanShifted.hi = N3.frac (176791694662987967889558666228032822118935328552306249237272874518837418048201135196231402431165796023455822305630729233912410089718491281980704081555910607197) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d27661b6f4d67a74
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (176791694662987967889558666228032822118935328552306249237272874518837418048201135196231402431165796023455822305630729233912410089718491281980704081555910607197 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43418618510657827101306153800800714807598570986725878387826356566528504817440893157117112874785944811195375459212063465520237720261566042624560798103341437173994706265718743 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082P07AtanShifted.hi) = N3.frac (43418618510657827101306153800800714807598570986725878387826356566528504817440893157117112874785944811195375459212063465520237720261566042624560798103341437173994706265718743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (176791694661440230834643865638285159798911810346709293663622150342008517979492024559725049110809769828452559398404204078327171606061741408746544939114872651427 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43418618510687347843011542974845251986988818910854449714240363883704215685740288009208518909092868867330413348663642172488009499090464650817984744556258834446234447728066601 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082P07AtanShifted.lo) = N3.frac (43418618510687347843011542974845251986988818910854449714240363883704215685740288009208518909092868867330413348663642172488009499090464650817984744556258834446234447728066601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G002082P07AtanPositive.lo = N3.frac (43418618510657827101306153800800714807598570986725878387826356566528504817440893157117112874785944811195375459212063465520237720261566042624560798103341437173994706265718743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85e30e91919196a1
  have hBridge46 : q11EdgeS002G002082P07AtanPositive.hi = N3.frac (43418618510687347843011542974845251986988818910854449714240363883704215685740288009208518909092868867330413348663642172488009499090464650817984744556258834446234447728066601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ff236bddbb3d9eb
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (43418618510657827101306153800800714807598570986725878387826356566528504817440893157117112874785944811195375459212063465520237720261566042624560798103341437173994706265718743 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43418618510657827101306153800800714807598570986725878387826356566528504817440893157117112874785944811195375459212063465520237720261566042624560798103341437173994706265718743 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082P07AtanShifted.hi) = q11EdgeS002G002082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (43418618510687347843011542974845251986988818910854449714240363883704215685740288009208518909092868867330413348663642172488009499090464650817984744556258834446234447728066601 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43418618510687347843011542974845251986988818910854449714240363883704215685740288009208518909092868867330413348663642172488009499090464650817984744556258834446234447728066601 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082P07AtanShifted.lo) = q11EdgeS002G002082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G002082P07AtanValue_exact : atanI q11EdgeS002G002082P07AtanArgument = q11EdgeS002G002082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G002082P07AtanArgument q11EdgeS002G002082P07AtanMagnitude q11EdgeS002G002082P07AtanPositive q11EdgeS002G002082P07AtanValue
    q11EdgeS002G002082P07AtanMagnitude_exact q11EdgeS002G002082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P07AtanArgument = N3.frac (31907012839914024443) (3627434138750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3627434138750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3627434138749999999 rfl
  have hInt7 : (0 : Int) * 3627434138750000000 ≤ (31907012839914024443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31907012839914024443 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G002082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082P07AtanPositive.lo = N3.frac (43418618510657827101306153800800714807598570986725878387826356566528504817440893157117112874785944811195375459212063465520237720261566042624560798103341437173994706265718743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85e30e91919196a1
  have hBridge10 : q11EdgeS002G002082P07AtanPositive.hi = N3.frac (43418618510687347843011542974845251986988818910854449714240363883704215685740288009208518909092868867330413348663642172488009499090464650817984744556258834446234447728066601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ff236bddbb3d9eb
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1602642307232 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (43418618510657827101306153800800714807598570986725878387826356566528504817440893157117112874785944811195375459212063465520237720261566042624560798103341437173994706265718743 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15442500411146754285388914469141419607398409627717660661174039222367477456456498281321916082672401778251722021879967676941923104031530634264067498268345622627401502522605568 rfl
  have hInt13 : (43418618510657827101306153800800714807598570986725878387826356566528504817440893157117112874785944811195375459212063465520237720261566042624560798103341437173994706265718743 : Int) * 1099511627776 < ((1602642307232 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14345354120708136731731111771989732677773032991274228923123912227307340090826040168115841757493326051821346803680828969241953930536026442521222102794975977372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS002G002082P07AtanPositive.lo) = N3.frac (1602642307232) 1099511627776 := root129_rdn_cert (1602642307232 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1602642307234 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (43418618510687347843011542974845251986988818910854449714240363883704215685740288009208518909092868867330413348663642172488009499090464650817984744556258834446234447728066601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18113044644939164253546131859933481521037372423510381271916667586494650647950566553239127191154583046519497227435232742595409753476387580783846716074604375210893466849509375 rfl
  have hInt17 : (43418618510687347843011542974845251986988818910854449714240363883704215685740288009208518909092868867330413348663642172488009499090464650817984744556258834446234447728066601 : Int) * 1099511627776 ≤ (1602642307234 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11674809886915726763573894381197670764134070195481508312381283863180166899331971896198630649011144783553571598125563903588467281091169496001442884988717224789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS002G002082P07AtanPositive.hi) = N3.frac (1602642307234) 1099511627776 := root129_rup_cert (1602642307234 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G002082P07AtanValue.lo = N3.frac (50082572101) (34359738368) := rfl
  have hBridge20 : q11EdgeS002G002082P07AtanValue.hi = N3.frac (801321153617) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1602642307232 : Int) * 34359738368 = (50082572101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G002082P07AtanPositive.lo) = q11EdgeS002G002082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1602642307234 : Int) * 549755813888 = (801321153617 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G002082P07AtanPositive.hi) = q11EdgeS002G002082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G002082P07 : EV := ⟨⟨((-821727576827 : Rat) / 1099511627776), ((-102715947103 : Rat) / 137438953472)⟩, ⟨((270880543999 : Rat) / 1099511627776), ((541761088001 : Rat) / 2199023255552)⟩, ⟨((50082572101 : Rat) / 34359738368), ((801321153617 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G002082P07AtU_exact : edge q11EdgeS002G002082P07U q11EdgeS002G002082Y = q11EdgeS002G002082P07 := by
  refine q11Edge082_exact q11EdgeS002G002082P07U q11EdgeS002G002082Y q11EdgeS002G002082P07LogArgument q11EdgeS002G002082P07AtanArgument q11EdgeS002G002082P07LogValue q11EdgeS002G002082P07AtanValue q11EdgeS002G002082P07
    q11EdgeS002G002082P07LogArgument_exact q11EdgeS002G002082P07AtanArgument_exact q11EdgeS002G002082P07LogValue_exact q11EdgeS002G002082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P07U = N3.frac (31907012839914024443) (25100366342601925625) := rfl
  have hBridge5 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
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
  have hInt17 : 0 < (25100366342601925625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25100366342601925624 rfl
  have hInt18 : (0 : Int) * 25100366342601925625 ≤ (31907012839914024443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31907012839914024443 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G002082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40160586148163081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40160586148163080 rfl
  have hInt22 : (0 : Int) * 40160586148163081 ≤ (5803894622000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5803894622000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G002082P07LogValue.lo = N3.frac (270880543999) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G002082P07LogValue.hi = N3.frac (541761088001) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (270880543999 : Int) * (1099511627776 : Int) = (270880543999 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P07LogValue.lo) = N3.frac (270880543999) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (541761088001 : Int) * (2199023255552 : Int) = (541761088001 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P07LogValue.hi) = N3.frac (541761088001) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G002082P07AtanValue.lo = N3.frac (50082572101) (34359738368) := rfl
  have hBridge37 : q11EdgeS002G002082P07AtanValue.hi = N3.frac (801321153617) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((270880543999 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-828631083777 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P07LogValue.lo) - (1 : Rat)) = N3.frac (-828631083777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25100366342601925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27598144655128166939135836160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31907012839914024443 : Int) * (-828631083777 : Int) * (27598144655128166939135836160000 : Int) = (-26439142629624612677704758761211 : Int) * 25100366342601925625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P07LogValue.lo) - (1 : Rat))) = N3.frac (-26439142629624612677704758761211) (27598144655128166939135836160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10780525255909440210599936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5803894622000000 : Int) * (50082572101 : Int) * (10780525255909440210599936 : Int) = (2270890397444696412671875 : Int) * 40160586148163081 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS002G002082Y * q11EdgeS002G002082P07AtanValue.lo) = N3.frac (2270890397444696412671875) (10780525255909440210599936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27598144655128166939135836160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10780525255909440210599936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27598144655128166939135836160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-26439142629624612677704758761211 : Int) * 10780525255909440210599936 + (2270890397444696412671875 : Int) * 27598144655128166939135836160000) * (27598144655128166939135836160000 : Int) = (-20625663212166189861264758761211 : Int) * 27598144655128166939135836160000 * 10780525255909440210599936 := rfl
  have hBridge57 : ((q11EdgeS002G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P07AtanValue.lo)) = N3.frac (-20625663212166189861264758761211) (27598144655128166939135836160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((541761088001 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1657262167551 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1657262167551) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25100366342601925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55196289310256333878271672320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31907012839914024443 : Int) * (-1657262167551 : Int) * (55196289310256333878271672320000 : Int) = (-52878285259153504316889775449093 : Int) * 25100366342601925625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P07LogValue.hi) - (1 : Rat))) = N3.frac (-52878285259153504316889775449093) (55196289310256333878271672320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172488404094551043369598976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5803894622000000 : Int) * (801321153617 : Int) * (172488404094551043369598976 : Int) = (36334246359160485529484375 : Int) * 40160586148163081 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G002082Y * q11EdgeS002G002082P07AtanValue.hi) = N3.frac (36334246359160485529484375) (172488404094551043369598976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55196289310256333878271672320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172488404094551043369598976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55196289310256333878271672320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-52878285259153504316889775449093 : Int) * 172488404094551043369598976 + (36334246359160485529484375 : Int) * 55196289310256333878271672320000) * (55196289310256333878271672320000 : Int) = (-41251326424222148947454775449093 : Int) * 55196289310256333878271672320000 * 172488404094551043369598976 := rfl
  have hBridge77 : ((q11EdgeS002G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P07AtanValue.hi)) = N3.frac (-41251326424222148947454775449093) (55196289310256333878271672320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27598144655128166939135836160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-821727576827 : Int) * 27598144655128166939135836160000 ≤ (-20625663212166189861264758761211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11081956619341725512220765323264 rfl
  have hInt80 : (-20625663212166189861264758761211 : Int) * 1099511627776 < ((-821727576827 : Int)+1) * 27598144655128166939135836160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16516188035786441426915070836735 rfl
  have hBridge81 : (rdn ((q11EdgeS002G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P07AtanValue.lo))) = N3.frac (-821727576827) 1099511627776 := root129_rdn_cert (-821727576827 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55196289310256333878271672320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-821727576824 : Int)-1) * 55196289310256333878271672320000 < (-41251326424222148947454775449093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32971353551610568377220131192831 rfl
  have hInt84 : (-41251326424222148947454775449093 : Int) * 1099511627776 ≤ (-821727576824 : Int) * 55196289310256333878271672320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22224935758645765501051541127168 rfl
  have hBridge85 : (rup ((q11EdgeS002G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P07AtanValue.hi))) = N3.frac (-821727576824) 1099511627776 := root129_rup_cert (-821727576824 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G002082P07.g.lo = N3.frac (-821727576827) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-821727576827 : Int) * 1099511627776 = (-821727576827 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P07AtanValue.lo))) = q11EdgeS002G002082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G002082P07.g.hi = N3.frac (-102715947103) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-821727576824 : Int) * 137438953472 = (-102715947103 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P07AtanValue.hi))) = q11EdgeS002G002082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G002082P07.l.lo = N3.frac (270880543999) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (270880543999 : Int) * 1099511627776 = (270880543999 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P07LogValue.lo) = q11EdgeS002G002082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G002082P07.l.hi = N3.frac (541761088001) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (541761088001 : Int) * 2199023255552 = (541761088001 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P07LogValue.hi) = q11EdgeS002G002082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G002082P07.a.lo = N3.frac (50082572101) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (50082572101 : Int) * 34359738368 = (50082572101 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS002G002082P07AtanValue.lo = q11EdgeS002G002082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G002082P07.a.hi = N3.frac (801321153617) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (801321153617 : Int) * 549755813888 = (801321153617 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G002082P07AtanValue.hi = q11EdgeS002G002082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G002082P07_exact : edge (q11EdgeS002G002082X - pinnedEdge 7) q11EdgeS002G002082Y = q11EdgeS002G002082P07 := by
  rw [q11EdgeS002G002082P07U_exact]
  exact q11EdgeS002G002082P07AtU_exact

end Li2Lean.P0.Q11Data
end
