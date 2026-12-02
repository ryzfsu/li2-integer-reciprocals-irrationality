/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G019.Coordinates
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
def q11EdgeS003G019082P03U : Rat := ((552321131723956716639 : Rat) / 318132570015535711250)
def q11EdgeS003G019082P03LogArgument : Rat := ((314289182679604478884225387484721339456321 : Rat) / 101208332104689731493722183324043376562500)
def q11EdgeS003G019082P03AtanArgument : Rat := ((184107043907985572213 : Rat) / 32025250681250000000)
theorem q11EdgeS003G019082P03U_exact : q11EdgeS003G019082X - pinnedEdge 3 = q11EdgeS003G019082P03U := by
  have hBridge1 : q11EdgeS003G019082X = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318132570015535711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004615951934666144681 : Int) * 32 - (20 : Int) * 1272530280062142845000) * (318132570015535711250 : Int) = (552321131723956716639 : Int) * 1272530280062142845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G019082X - pinnedEdge 3) = N3.frac (552321131723956716639) (318132570015535711250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G019082P03U = N3.frac (552321131723956716639) (318132570015535711250) := rfl
  have hInt9 : (318132570015535711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (318132570015535711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (552321131723956716639 : Int) * 318132570015535711250 = (552321131723956716639 : Int) * 318132570015535711250 := rfl
  have hBridge12 : (q11EdgeS003G019082X - pinnedEdge 3) = q11EdgeS003G019082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G019082P03LogArgument_exact : q11EdgeS003G019082P03U ^ 2 + q11EdgeS003G019082Y ^ 2 = q11EdgeS003G019082P03LogArgument := by
  have hBridge1 : q11EdgeS003G019082P03U = N3.frac (552321131723956716639) (318132570015535711250) := rfl
  have hInt2 : (318132570015535711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (318132570015535711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101208332104689731493722183324043376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (552321131723956716639 : Int) * (552321131723956716639 : Int) * (101208332104689731493722183324043376562500 : Int) = (305058632548832346582311324984721339456321 : Int) * 318132570015535711250 * 318132570015535711250 := rfl
  have hBridge6 : (q11EdgeS003G019082P03U * q11EdgeS003G019082P03U) = N3.frac (305058632548832346582311324984721339456321) (101208332104689731493722183324043376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P03U ^ 2) = (q11EdgeS003G019082P03U * q11EdgeS003G019082P03U) := pow_two q11EdgeS003G019082P03U
  have hBridge8 : (q11EdgeS003G019082P03U ^ 2) = N3.frac (305058632548832346582311324984721339456321) (101208332104689731493722183324043376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt10 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64773332547001428155982197327387761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76860601635000000 : Int) * (76860601635000000 : Int) * (64773332547001428155982197327387761 : Int) = (5907552083694164673225000000000000 : Int) * 254506056012428569 * 254506056012428569 := rfl
  have hBridge14 : (q11EdgeS003G019082Y * q11EdgeS003G019082Y) = N3.frac (5907552083694164673225000000000000) (64773332547001428155982197327387761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G019082Y ^ 2) = (q11EdgeS003G019082Y * q11EdgeS003G019082Y) := pow_two q11EdgeS003G019082Y
  have hBridge16 : (q11EdgeS003G019082Y ^ 2) = N3.frac (5907552083694164673225000000000000) (64773332547001428155982197327387761) := hBridge15.trans hBridge14
  have hInt17 : (101208332104689731493722183324043376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64773332547001428155982197327387761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101208332104689731493722183324043376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((305058632548832346582311324984721339456321 : Int) * 64773332547001428155982197327387761 + (5907552083694164673225000000000000 : Int) * 101208332104689731493722183324043376562500) * (101208332104689731493722183324043376562500 : Int) = (314289182679604478884225387484721339456321 : Int) * 101208332104689731493722183324043376562500 * 64773332547001428155982197327387761 := rfl
  have hBridge21 : ((q11EdgeS003G019082P03U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = N3.frac (314289182679604478884225387484721339456321) (101208332104689731493722183324043376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G019082P03LogArgument = N3.frac (314289182679604478884225387484721339456321) (101208332104689731493722183324043376562500) := rfl
  have hInt23 : (101208332104689731493722183324043376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (101208332104689731493722183324043376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (314289182679604478884225387484721339456321 : Int) * 101208332104689731493722183324043376562500 = (314289182679604478884225387484721339456321 : Int) * 101208332104689731493722183324043376562500 := rfl
  have hBridge26 : ((q11EdgeS003G019082P03U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = q11EdgeS003G019082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G019082P03AtanArgument_exact : q11EdgeS003G019082P03U / q11EdgeS003G019082Y = q11EdgeS003G019082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G019082P03U = N3.frac (552321131723956716639) (318132570015535711250) := rfl
  have hBridge2 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt3 : (318132570015535711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32025250681250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (76860601635000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (552321131723956716639 : Int) * 254506056012428569 * (32025250681250000000 : Int) = (184107043907985572213 : Int) * 318132570015535711250 * (76860601635000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G019082P03U / q11EdgeS003G019082Y) = N3.frac (184107043907985572213) (32025250681250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G019082P03AtanArgument = N3.frac (184107043907985572213) (32025250681250000000) := rfl
  have hInt10 : (32025250681250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32025250681250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (184107043907985572213 : Int) * 32025250681250000000 = (184107043907985572213 : Int) * 32025250681250000000 := rfl
  have hBridge13 : (q11EdgeS003G019082P03U / q11EdgeS003G019082Y) = q11EdgeS003G019082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G019082P03LogK : Int := 2
def q11EdgeS003G019082P03LogDown : Rat := ((426798618817 : Rat) / 549755813888)
def q11EdgeS003G019082P03LogUp : Rat := ((853597237635 : Rat) / 1099511627776)
def q11EdgeS003G019082P03LogY : Rat := ((-122957195071 : Rat) / 976554432705)
theorem q11EdgeS003G019082P03LogK_exact : logRed q11EdgeS003G019082P03LogArgument = q11EdgeS003G019082P03LogK := by
  have hBridge1 : q11EdgeS003G019082P03LogArgument = N3.frac (314289182679604478884225387484721339456321) (101208332104689731493722183324043376562500) := rfl
  have hInt2 : (101208332104689731493722183324043376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-18672214135436831918019485283280065171919 : Int) * 314289182679604478884225387484721339456321 + (57984108594682290719245650517590113388388 : Int) * 101208332104689731493722183324043376562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G019082P03LogArgument.num = (314289182679604478884225387484721339456321 : Int) ∧ q11EdgeS003G019082P03LogArgument.den = (101208332104689731493722183324043376562500 : Nat) := N3.canonical hInt2 (-18672214135436831918019485283280065171919) (57984108594682290719245650517590113388388) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 314289182679604478884225387484721339456321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (314289182679604478884225387484721339456321 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 314289182679604478884225387484721339456321 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 101208332104689731493722183324043376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (101208332104689731493722183324043376562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 101208332104689731493722183324043376562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (101208332104689731493722183324043376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (202416664209379462987444366648086753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (314289182679604478884225387484721339456321 : Int) * 1 * (202416664209379462987444366648086753125000 : Int) = (314289182679604478884225387484721339456321 : Int) * 101208332104689731493722183324043376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G019082P03LogArgument / pow2z (1 : Int)) = N3.frac (314289182679604478884225387484721339456321) (202416664209379462987444366648086753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (202416664209379462987444366648086753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202416664209379462987444366648086753124999 rfl
  have hInt41 : (4 : Int) * 202416664209379462987444366648086753125000 < (314289182679604478884225387484721339456321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133200891201295584702898695861817005868962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G019082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G019082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G019082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 314289182679604478884225387484721339456321 : Int) - (Nat.log2 101208332104689731493722183324043376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G019082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G019082P03LogDown_exact : rdn (q11EdgeS003G019082P03LogArgument / pow2z q11EdgeS003G019082P03LogK) = q11EdgeS003G019082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G019082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G019082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P03LogArgument = N3.frac (314289182679604478884225387484721339456321) (101208332104689731493722183324043376562500) := rfl
  have hInt10 : (101208332104689731493722183324043376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (314289182679604478884225387484721339456321 : Int) * 1 * (404833328418758925974888733296173506250000 : Int) = (314289182679604478884225387484721339456321 : Int) * 101208332104689731493722183324043376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P03LogArgument / pow2z q11EdgeS003G019082P03LogK) = N3.frac (314289182679604478884225387484721339456321) (404833328418758925974888733296173506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (404833328418758925974888733296173506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (853597237634 : Int) * 404833328418758925974888733296173506250000 ≤ (314289182679604478884225387484721339456321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10017655109162850067233758006323349872096 rfl
  have hInt18 : (314289182679604478884225387484721339456321 : Int) * 1099511627776 < ((853597237634 : Int)+1) * 404833328418758925974888733296173506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394815673309596075907654975289850156377903 rfl
  have hBridge19 : (rdn (q11EdgeS003G019082P03LogArgument / pow2z q11EdgeS003G019082P03LogK)) = N3.frac (853597237634) 1099511627776 := root129_rdn_cert (853597237634 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082P03LogDown = N3.frac (426798618817) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (853597237634 : Int) * 549755813888 = (426798618817 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G019082P03LogArgument / pow2z q11EdgeS003G019082P03LogK)) = q11EdgeS003G019082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082P03LogUp_exact : rup (q11EdgeS003G019082P03LogArgument / pow2z q11EdgeS003G019082P03LogK) = q11EdgeS003G019082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G019082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G019082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P03LogArgument = N3.frac (314289182679604478884225387484721339456321) (101208332104689731493722183324043376562500) := rfl
  have hInt10 : (101208332104689731493722183324043376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (314289182679604478884225387484721339456321 : Int) * 1 * (404833328418758925974888733296173506250000 : Int) = (314289182679604478884225387484721339456321 : Int) * 101208332104689731493722183324043376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P03LogArgument / pow2z q11EdgeS003G019082P03LogK) = N3.frac (314289182679604478884225387484721339456321) (404833328418758925974888733296173506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (404833328418758925974888733296173506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((853597237635 : Int)-1) * 404833328418758925974888733296173506250000 < (314289182679604478884225387484721339456321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10017655109162850067233758006323349872095 rfl
  have hInt18 : (314289182679604478884225387484721339456321 : Int) * 1099511627776 ≤ (853597237635 : Int) * 404833328418758925974888733296173506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394815673309596075907654975289850156377904 rfl
  have hBridge19 : (rup (q11EdgeS003G019082P03LogArgument / pow2z q11EdgeS003G019082P03LogK)) = N3.frac (853597237635) 1099511627776 := root129_rup_cert (853597237635 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082P03LogUp = N3.frac (853597237635) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (853597237635 : Int) * 1099511627776 = (853597237635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G019082P03LogArgument / pow2z q11EdgeS003G019082P03LogK)) = q11EdgeS003G019082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082P03LogY_exact : logCoordinate q11EdgeS003G019082P03LogDown = q11EdgeS003G019082P03LogY := by
  have hBridge1 : q11EdgeS003G019082P03LogDown = N3.frac (426798618817) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((426798618817 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-122957195071 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G019082P03LogDown - (1 : Rat)) = N3.frac (-122957195071) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((426798618817 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (976554432705 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G019082P03LogDown + (1 : Rat)) = N3.frac (976554432705) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-122957195071 : Int) * 549755813888 * (976554432705 : Int) = (-122957195071 : Int) * 549755813888 * (976554432705 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G019082P03LogDown - (1 : Rat)) / (q11EdgeS003G019082P03LogDown + (1 : Rat))) = N3.frac (-122957195071) (976554432705) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G019082P03LogDown = ((q11EdgeS003G019082P03LogDown - (1 : Rat)) / (q11EdgeS003G019082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G019082P03LogDown = N3.frac (-122957195071) (976554432705) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G019082P03LogY = N3.frac (-122957195071) (976554432705) := rfl
  have hInt23 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-122957195071 : Int) * 976554432705 = (-122957195071 : Int) * 976554432705 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G019082P03LogDown = q11EdgeS003G019082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G019082P03LogH0 : Rat := ((20353772846222055498439415156660359580174930240427434222316635288470292684795687076947966712269960271313692168745454344244 : Rat) / 20245757340871869926061338465708298208190624724215786327794391347547380833966672472746752808753422909411523848925380859375)
def q11EdgeS003G019082P03LogH1 : Rat := ((7144604735065695661618598304520382390102660531350832450147516425617833792389849781651007820749509 : Rat) / 21229565999084812078468416338728373555928968610949408413182820878354670174951621339662193530859375)
def q11EdgeS003G019082P03LogH2 : Rat := ((4503281560634839001926176353157063156807069011012426245932312420698539424 : Rat) / 22261181190769377305837463945171399328294754170386072773745510556976859375)
def q11EdgeS003G019082P03LogH3 : Rat := ((3376354640179637494423566002757266521913758092989 : Rat) / 23342925994324494209690721435654512761955159499375)
def q11EdgeS003G019082P03LogH4 : Rat := ((393567052102636282594172 : Rat) / 3496748053464542703262425)
def q11EdgeS003G019082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082P03LogP1 : Rat := ((15118471819727946695041 : Rat) / 953658560035784373617025)
def q11EdgeS003G019082P03LogP2 : Rat := ((228568190163908051950952997489979114653991681 : Rat) / 909464649129525748429508627363162834881369850625)
def q11EdgeS003G019082P03LogP3 : Rat := ((3455601741879262332948990533244131746548105830087426195442257953921 : Rat) / 867318747692313401526134958902781792011483928716340497678396515206890625)
def q11EdgeS003G019082P03LogP4 : Rat := ((52243417554804433548576440317074445475223050464913635941167008917145439267206386817205761 : Rat) / 827125948016291379680587649560845722958271504322704223890239774481350786037076156090734812890625)
def q11EdgeS003G019082P03LogP5 : Rat := ((789840636068591139807077929393805751901382479898658029483595206099252227143495168667227476179381223714415331201 : Rat) / 788795740553449477638753446715907722397037326917498168615365896657690162362337888548574784756626866600448981126962890625)
def q11EdgeS003G019082P03LogP6 : Rat := ((11941183398478991978841608951884781566322911135161942772666893975388682379248540480828696327573127917597450804295188818996389359274241 : Rat) / 752241810098562793365208366549601764166407877886109542497737686213500067432007729500290051870790892457306477275716008119134233015147480712890625)
theorem q11EdgeS003G019082P03LogH6_exact : hsum (q11EdgeS003G019082P03LogY ^ 2) 6 0 = q11EdgeS003G019082P03LogH6 := by
  have hBridge1 : q11EdgeS003G019082P03LogY = N3.frac (-122957195071) (976554432705) := rfl
  have hInt2 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122957195071 : Int) * (-122957195071 : Int) * (953658560035784373617025 : Int) = (15118471819727946695041 : Int) * 976554432705 * 976554432705 := rfl
  have hBridge6 : (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) = N3.frac (15118471819727946695041) (953658560035784373617025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P03LogY ^ 2) = (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) := pow_two q11EdgeS003G019082P03LogY
  have hBridge8 : (q11EdgeS003G019082P03LogY ^ 2) = N3.frac (15118471819727946695041) (953658560035784373617025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G019082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G019082P03LogH5_exact : hsum (q11EdgeS003G019082P03LogY ^ 2) 5 1 = q11EdgeS003G019082P03LogH5 := by
  have hBridge1 : q11EdgeS003G019082P03LogY = N3.frac (-122957195071) (976554432705) := rfl
  have hInt2 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122957195071 : Int) * (-122957195071 : Int) * (953658560035784373617025 : Int) = (15118471819727946695041 : Int) * 976554432705 * 976554432705 := rfl
  have hBridge6 : (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) = N3.frac (15118471819727946695041) (953658560035784373617025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P03LogY ^ 2) = (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) := pow_two q11EdgeS003G019082P03LogY
  have hBridge8 : (q11EdgeS003G019082P03LogY ^ 2) = N3.frac (15118471819727946695041) (953658560035784373617025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15118471819727946695041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 953658560035784373617025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G019082P03LogY ^ 2) * q11EdgeS003G019082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082P03LogY ^ 2) * q11EdgeS003G019082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082P03LogY ^ 2) * q11EdgeS003G019082P03LogH6)) = q11EdgeS003G019082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P03LogY ^ 2) 5 0 q11EdgeS003G019082P03LogH6 q11EdgeS003G019082P03LogH5 q11EdgeS003G019082P03LogH6_exact hBridge32
theorem q11EdgeS003G019082P03LogH4_exact : hsum (q11EdgeS003G019082P03LogY ^ 2) 4 2 = q11EdgeS003G019082P03LogH4 := by
  have hBridge1 : q11EdgeS003G019082P03LogY = N3.frac (-122957195071) (976554432705) := rfl
  have hInt2 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122957195071 : Int) * (-122957195071 : Int) * (953658560035784373617025 : Int) = (15118471819727946695041 : Int) * 976554432705 * 976554432705 := rfl
  have hBridge6 : (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) = N3.frac (15118471819727946695041) (953658560035784373617025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P03LogY ^ 2) = (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) := pow_two q11EdgeS003G019082P03LogY
  have hBridge8 : (q11EdgeS003G019082P03LogY ^ 2) = N3.frac (15118471819727946695041) (953658560035784373617025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P03LogH4 = N3.frac (393567052102636282594172) (3496748053464542703262425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10490244160393628109787275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15118471819727946695041 : Int) * (1 : Int) * (10490244160393628109787275 : Int) = (15118471819727946695041 : Int) * 953658560035784373617025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G019082P03LogY ^ 2) * q11EdgeS003G019082P03LogH5) = N3.frac (15118471819727946695041) (10490244160393628109787275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10490244160393628109787275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3496748053464542703262425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10490244160393628109787275 + (15118471819727946695041 : Int) * 9) * (3496748053464542703262425 : Int) = (393567052102636282594172 : Int) * 9 * 10490244160393628109787275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082P03LogY ^ 2) * q11EdgeS003G019082P03LogH5)) = N3.frac (393567052102636282594172) (3496748053464542703262425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3496748053464542703262425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3496748053464542703262425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (393567052102636282594172 : Int) * 3496748053464542703262425 = (393567052102636282594172 : Int) * 3496748053464542703262425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082P03LogY ^ 2) * q11EdgeS003G019082P03LogH5)) = q11EdgeS003G019082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P03LogY ^ 2) 4 1 q11EdgeS003G019082P03LogH5 q11EdgeS003G019082P03LogH4 q11EdgeS003G019082P03LogH5_exact hBridge32
theorem q11EdgeS003G019082P03LogH3_exact : hsum (q11EdgeS003G019082P03LogY ^ 2) 3 3 = q11EdgeS003G019082P03LogH3 := by
  have hBridge1 : q11EdgeS003G019082P03LogY = N3.frac (-122957195071) (976554432705) := rfl
  have hInt2 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122957195071 : Int) * (-122957195071 : Int) * (953658560035784373617025 : Int) = (15118471819727946695041 : Int) * 976554432705 * 976554432705 := rfl
  have hBridge6 : (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) = N3.frac (15118471819727946695041) (953658560035784373617025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P03LogY ^ 2) = (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) := pow_two q11EdgeS003G019082P03LogY
  have hBridge8 : (q11EdgeS003G019082P03LogY ^ 2) = N3.frac (15118471819727946695041) (953658560035784373617025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P03LogH3 = N3.frac (3376354640179637494423566002757266521913758092989) (23342925994324494209690721435654512761955159499375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P03LogH4 = N3.frac (393567052102636282594172) (3496748053464542703262425) := rfl
  have hInt19 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3496748053464542703262425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3334703713474927744241531633664930394565022785625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15118471819727946695041 : Int) * (393567052102636282594172 : Int) * (3334703713474927744241531633664930394565022785625 : Int) = (5950132386387107168862052727476589621247901052 : Int) * 953658560035784373617025 * 3496748053464542703262425 := rfl
  have hBridge23 : ((q11EdgeS003G019082P03LogY ^ 2) * q11EdgeS003G019082P03LogH4) = N3.frac (5950132386387107168862052727476589621247901052) (3334703713474927744241531633664930394565022785625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3334703713474927744241531633664930394565022785625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23342925994324494209690721435654512761955159499375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3334703713474927744241531633664930394565022785625 + (5950132386387107168862052727476589621247901052 : Int) * 7) * (23342925994324494209690721435654512761955159499375 : Int) = (3376354640179637494423566002757266521913758092989 : Int) * 7 * 3334703713474927744241531633664930394565022785625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082P03LogY ^ 2) * q11EdgeS003G019082P03LogH4)) = N3.frac (3376354640179637494423566002757266521913758092989) (23342925994324494209690721435654512761955159499375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23342925994324494209690721435654512761955159499375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23342925994324494209690721435654512761955159499375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3376354640179637494423566002757266521913758092989 : Int) * 23342925994324494209690721435654512761955159499375 = (3376354640179637494423566002757266521913758092989 : Int) * 23342925994324494209690721435654512761955159499375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082P03LogY ^ 2) * q11EdgeS003G019082P03LogH4)) = q11EdgeS003G019082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P03LogY ^ 2) 3 2 q11EdgeS003G019082P03LogH4 q11EdgeS003G019082P03LogH3 q11EdgeS003G019082P03LogH4_exact hBridge32
theorem q11EdgeS003G019082P03LogH2_exact : hsum (q11EdgeS003G019082P03LogY ^ 2) 2 4 = q11EdgeS003G019082P03LogH2 := by
  have hBridge1 : q11EdgeS003G019082P03LogY = N3.frac (-122957195071) (976554432705) := rfl
  have hInt2 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122957195071 : Int) * (-122957195071 : Int) * (953658560035784373617025 : Int) = (15118471819727946695041 : Int) * 976554432705 * 976554432705 := rfl
  have hBridge6 : (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) = N3.frac (15118471819727946695041) (953658560035784373617025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P03LogY ^ 2) = (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) := pow_two q11EdgeS003G019082P03LogY
  have hBridge8 : (q11EdgeS003G019082P03LogY ^ 2) = N3.frac (15118471819727946695041) (953658560035784373617025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P03LogH2 = N3.frac (4503281560634839001926176353157063156807069011012426245932312420698539424) (22261181190769377305837463945171399328294754170386072773745510556976859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P03LogH3 = N3.frac (3376354640179637494423566002757266521913758092989) (23342925994324494209690721435654512761955159499375) := rfl
  have hInt19 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23342925994324494209690721435654512761955159499375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22261181190769377305837463945171399328294754170386072773745510556976859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15118471819727946695041 : Int) * (3376354640179637494423566002757266521913758092989 : Int) * (22261181190769377305837463945171399328294754170386072773745510556976859375 : Int) = (51045322480963540758683564122783291148118176935211691183210309303167549 : Int) * 953658560035784373617025 * 23342925994324494209690721435654512761955159499375 := rfl
  have hBridge23 : ((q11EdgeS003G019082P03LogY ^ 2) * q11EdgeS003G019082P03LogH3) = N3.frac (51045322480963540758683564122783291148118176935211691183210309303167549) (22261181190769377305837463945171399328294754170386072773745510556976859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22261181190769377305837463945171399328294754170386072773745510556976859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22261181190769377305837463945171399328294754170386072773745510556976859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22261181190769377305837463945171399328294754170386072773745510556976859375 + (51045322480963540758683564122783291148118176935211691183210309303167549 : Int) * 5) * (22261181190769377305837463945171399328294754170386072773745510556976859375 : Int) = (4503281560634839001926176353157063156807069011012426245932312420698539424 : Int) * 5 * 22261181190769377305837463945171399328294754170386072773745510556976859375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082P03LogY ^ 2) * q11EdgeS003G019082P03LogH3)) = N3.frac (4503281560634839001926176353157063156807069011012426245932312420698539424) (22261181190769377305837463945171399328294754170386072773745510556976859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22261181190769377305837463945171399328294754170386072773745510556976859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22261181190769377305837463945171399328294754170386072773745510556976859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4503281560634839001926176353157063156807069011012426245932312420698539424 : Int) * 22261181190769377305837463945171399328294754170386072773745510556976859375 = (4503281560634839001926176353157063156807069011012426245932312420698539424 : Int) * 22261181190769377305837463945171399328294754170386072773745510556976859375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082P03LogY ^ 2) * q11EdgeS003G019082P03LogH3)) = q11EdgeS003G019082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P03LogY ^ 2) 2 3 q11EdgeS003G019082P03LogH3 q11EdgeS003G019082P03LogH2 q11EdgeS003G019082P03LogH3_exact hBridge32
theorem q11EdgeS003G019082P03LogH1_exact : hsum (q11EdgeS003G019082P03LogY ^ 2) 1 5 = q11EdgeS003G019082P03LogH1 := by
  have hBridge1 : q11EdgeS003G019082P03LogY = N3.frac (-122957195071) (976554432705) := rfl
  have hInt2 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122957195071 : Int) * (-122957195071 : Int) * (953658560035784373617025 : Int) = (15118471819727946695041 : Int) * 976554432705 * 976554432705 := rfl
  have hBridge6 : (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) = N3.frac (15118471819727946695041) (953658560035784373617025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P03LogY ^ 2) = (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) := pow_two q11EdgeS003G019082P03LogY
  have hBridge8 : (q11EdgeS003G019082P03LogY ^ 2) = N3.frac (15118471819727946695041) (953658560035784373617025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P03LogH1 = N3.frac (7144604735065695661618598304520382390102660531350832450147516425617833792389849781651007820749509) (21229565999084812078468416338728373555928968610949408413182820878354670174951621339662193530859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P03LogH2 = N3.frac (4503281560634839001926176353157063156807069011012426245932312420698539424) (22261181190769377305837463945171399328294754170386072773745510556976859375) := rfl
  have hInt19 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22261181190769377305837463945171399328294754170386072773745510556976859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21229565999084812078468416338728373555928968610949408413182820878354670174951621339662193530859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15118471819727946695041 : Int) * (4503281560634839001926176353157063156807069011012426245932312420698539424 : Int) * (21229565999084812078468416338728373555928968610949408413182820878354670174951621339662193530859375 : Int) = (68082735370758302129126191610924538126337661034362979086576132832943734072642668430276643796384 : Int) * 953658560035784373617025 * 22261181190769377305837463945171399328294754170386072773745510556976859375 := rfl
  have hBridge23 : ((q11EdgeS003G019082P03LogY ^ 2) * q11EdgeS003G019082P03LogH2) = N3.frac (68082735370758302129126191610924538126337661034362979086576132832943734072642668430276643796384) (21229565999084812078468416338728373555928968610949408413182820878354670174951621339662193530859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21229565999084812078468416338728373555928968610949408413182820878354670174951621339662193530859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21229565999084812078468416338728373555928968610949408413182820878354670174951621339662193530859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21229565999084812078468416338728373555928968610949408413182820878354670174951621339662193530859375 + (68082735370758302129126191610924538126337661034362979086576132832943734072642668430276643796384 : Int) * 3) * (21229565999084812078468416338728373555928968610949408413182820878354670174951621339662193530859375 : Int) = (7144604735065695661618598304520382390102660531350832450147516425617833792389849781651007820749509 : Int) * 3 * 21229565999084812078468416338728373555928968610949408413182820878354670174951621339662193530859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082P03LogY ^ 2) * q11EdgeS003G019082P03LogH2)) = N3.frac (7144604735065695661618598304520382390102660531350832450147516425617833792389849781651007820749509) (21229565999084812078468416338728373555928968610949408413182820878354670174951621339662193530859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21229565999084812078468416338728373555928968610949408413182820878354670174951621339662193530859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21229565999084812078468416338728373555928968610949408413182820878354670174951621339662193530859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7144604735065695661618598304520382390102660531350832450147516425617833792389849781651007820749509 : Int) * 21229565999084812078468416338728373555928968610949408413182820878354670174951621339662193530859375 = (7144604735065695661618598304520382390102660531350832450147516425617833792389849781651007820749509 : Int) * 21229565999084812078468416338728373555928968610949408413182820878354670174951621339662193530859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082P03LogY ^ 2) * q11EdgeS003G019082P03LogH2)) = q11EdgeS003G019082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P03LogY ^ 2) 1 4 q11EdgeS003G019082P03LogH2 q11EdgeS003G019082P03LogH1 q11EdgeS003G019082P03LogH2_exact hBridge32
theorem q11EdgeS003G019082P03LogH0_exact : hsum (q11EdgeS003G019082P03LogY ^ 2) 0 6 = q11EdgeS003G019082P03LogH0 := by
  have hBridge1 : q11EdgeS003G019082P03LogY = N3.frac (-122957195071) (976554432705) := rfl
  have hInt2 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122957195071 : Int) * (-122957195071 : Int) * (953658560035784373617025 : Int) = (15118471819727946695041 : Int) * 976554432705 * 976554432705 := rfl
  have hBridge6 : (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) = N3.frac (15118471819727946695041) (953658560035784373617025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P03LogY ^ 2) = (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) := pow_two q11EdgeS003G019082P03LogY
  have hBridge8 : (q11EdgeS003G019082P03LogY ^ 2) = N3.frac (15118471819727946695041) (953658560035784373617025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P03LogH0 = N3.frac (20353772846222055498439415156660359580174930240427434222316635288470292684795687076947966712269960271313692168745454344244) (20245757340871869926061338465708298208190624724215786327794391347547380833966672472746752808753422909411523848925380859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P03LogH1 = N3.frac (7144604735065695661618598304520382390102660531350832450147516425617833792389849781651007820749509) (21229565999084812078468416338728373555928968610949408413182820878354670174951621339662193530859375) := rfl
  have hInt19 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21229565999084812078468416338728373555928968610949408413182820878354670174951621339662193530859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20245757340871869926061338465708298208190624724215786327794391347547380833966672472746752808753422909411523848925380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15118471819727946695041 : Int) * (7144604735065695661618598304520382390102660531350832450147516425617833792389849781651007820749509 : Int) * (20245757340871869926061338465708298208190624724215786327794391347547380833966672472746752808753422909411523848925380859375 : Int) = (108015505350185572378076690952061371984305516211647894522243940922911850829014604201213903516537361902168319820073484869 : Int) * 953658560035784373617025 * 21229565999084812078468416338728373555928968610949408413182820878354670174951621339662193530859375 := rfl
  have hBridge23 : ((q11EdgeS003G019082P03LogY ^ 2) * q11EdgeS003G019082P03LogH1) = N3.frac (108015505350185572378076690952061371984305516211647894522243940922911850829014604201213903516537361902168319820073484869) (20245757340871869926061338465708298208190624724215786327794391347547380833966672472746752808753422909411523848925380859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20245757340871869926061338465708298208190624724215786327794391347547380833966672472746752808753422909411523848925380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20245757340871869926061338465708298208190624724215786327794391347547380833966672472746752808753422909411523848925380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20245757340871869926061338465708298208190624724215786327794391347547380833966672472746752808753422909411523848925380859375 + (108015505350185572378076690952061371984305516211647894522243940922911850829014604201213903516537361902168319820073484869 : Int) * 1) * (20245757340871869926061338465708298208190624724215786327794391347547380833966672472746752808753422909411523848925380859375 : Int) = (20353772846222055498439415156660359580174930240427434222316635288470292684795687076947966712269960271313692168745454344244 : Int) * 1 * 20245757340871869926061338465708298208190624724215786327794391347547380833966672472746752808753422909411523848925380859375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082P03LogY ^ 2) * q11EdgeS003G019082P03LogH1)) = N3.frac (20353772846222055498439415156660359580174930240427434222316635288470292684795687076947966712269960271313692168745454344244) (20245757340871869926061338465708298208190624724215786327794391347547380833966672472746752808753422909411523848925380859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20245757340871869926061338465708298208190624724215786327794391347547380833966672472746752808753422909411523848925380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20245757340871869926061338465708298208190624724215786327794391347547380833966672472746752808753422909411523848925380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20353772846222055498439415156660359580174930240427434222316635288470292684795687076947966712269960271313692168745454344244 : Int) * 20245757340871869926061338465708298208190624724215786327794391347547380833966672472746752808753422909411523848925380859375 = (20353772846222055498439415156660359580174930240427434222316635288470292684795687076947966712269960271313692168745454344244 : Int) * 20245757340871869926061338465708298208190624724215786327794391347547380833966672472746752808753422909411523848925380859375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082P03LogY ^ 2) * q11EdgeS003G019082P03LogH1)) = q11EdgeS003G019082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P03LogY ^ 2) 0 5 q11EdgeS003G019082P03LogH1 q11EdgeS003G019082P03LogH0 q11EdgeS003G019082P03LogH1_exact hBridge32
theorem q11EdgeS003G019082P03LogP0_exact : (q11EdgeS003G019082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G019082P03LogP0 := by
  have hBridge1 : q11EdgeS003G019082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G019082P03LogP1_exact : (q11EdgeS003G019082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G019082P03LogP1 := by
  have hBridge1 : q11EdgeS003G019082P03LogP1 = N3.frac (15118471819727946695041) (953658560035784373617025) := rfl
  have hBridge2 : q11EdgeS003G019082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082P03LogY = N3.frac (-122957195071) (976554432705) := rfl
  have hInt4 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122957195071 : Int) * (-122957195071 : Int) * (953658560035784373617025 : Int) = (15118471819727946695041 : Int) * 976554432705 * 976554432705 := rfl
  have hBridge8 : (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) = N3.frac (15118471819727946695041) (953658560035784373617025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P03LogY ^ 2) = (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) := pow_two q11EdgeS003G019082P03LogY
  have hBridge10 : (q11EdgeS003G019082P03LogY ^ 2) = N3.frac (15118471819727946695041) (953658560035784373617025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (15118471819727946695041 : Int) * (953658560035784373617025 : Int) = (15118471819727946695041 : Int) * 1 * 953658560035784373617025 := rfl
  have hBridge15 : (q11EdgeS003G019082P03LogP0 * (q11EdgeS003G019082P03LogY ^ 2)) = N3.frac (15118471819727946695041) (953658560035784373617025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15118471819727946695041 : Int) * 953658560035784373617025 = (15118471819727946695041 : Int) * 953658560035784373617025 := rfl
  have hBridge19 : (q11EdgeS003G019082P03LogP0 * (q11EdgeS003G019082P03LogY ^ 2)) = q11EdgeS003G019082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P03LogY ^ 2) 0 q11EdgeS003G019082P03LogP0 q11EdgeS003G019082P03LogP1 q11EdgeS003G019082P03LogP0_exact hBridge19
theorem q11EdgeS003G019082P03LogP2_exact : (q11EdgeS003G019082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G019082P03LogP2 := by
  have hBridge1 : q11EdgeS003G019082P03LogP2 = N3.frac (228568190163908051950952997489979114653991681) (909464649129525748429508627363162834881369850625) := rfl
  have hBridge2 : q11EdgeS003G019082P03LogP1 = N3.frac (15118471819727946695041) (953658560035784373617025) := rfl
  have hBridge3 : q11EdgeS003G019082P03LogY = N3.frac (-122957195071) (976554432705) := rfl
  have hInt4 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122957195071 : Int) * (-122957195071 : Int) * (953658560035784373617025 : Int) = (15118471819727946695041 : Int) * 976554432705 * 976554432705 := rfl
  have hBridge8 : (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) = N3.frac (15118471819727946695041) (953658560035784373617025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P03LogY ^ 2) = (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) := pow_two q11EdgeS003G019082P03LogY
  have hBridge10 : (q11EdgeS003G019082P03LogY ^ 2) = N3.frac (15118471819727946695041) (953658560035784373617025) := hBridge9.trans hBridge8
  have hInt11 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (909464649129525748429508627363162834881369850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15118471819727946695041 : Int) * (15118471819727946695041 : Int) * (909464649129525748429508627363162834881369850625 : Int) = (228568190163908051950952997489979114653991681 : Int) * 953658560035784373617025 * 953658560035784373617025 := rfl
  have hBridge15 : (q11EdgeS003G019082P03LogP1 * (q11EdgeS003G019082P03LogY ^ 2)) = N3.frac (228568190163908051950952997489979114653991681) (909464649129525748429508627363162834881369850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (909464649129525748429508627363162834881369850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (909464649129525748429508627363162834881369850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (228568190163908051950952997489979114653991681 : Int) * 909464649129525748429508627363162834881369850625 = (228568190163908051950952997489979114653991681 : Int) * 909464649129525748429508627363162834881369850625 := rfl
  have hBridge19 : (q11EdgeS003G019082P03LogP1 * (q11EdgeS003G019082P03LogY ^ 2)) = q11EdgeS003G019082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P03LogY ^ 2) 1 q11EdgeS003G019082P03LogP1 q11EdgeS003G019082P03LogP2 q11EdgeS003G019082P03LogP1_exact hBridge19
theorem q11EdgeS003G019082P03LogP3_exact : (q11EdgeS003G019082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G019082P03LogP3 := by
  have hBridge1 : q11EdgeS003G019082P03LogP3 = N3.frac (3455601741879262332948990533244131746548105830087426195442257953921) (867318747692313401526134958902781792011483928716340497678396515206890625) := rfl
  have hBridge2 : q11EdgeS003G019082P03LogP2 = N3.frac (228568190163908051950952997489979114653991681) (909464649129525748429508627363162834881369850625) := rfl
  have hBridge3 : q11EdgeS003G019082P03LogY = N3.frac (-122957195071) (976554432705) := rfl
  have hInt4 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122957195071 : Int) * (-122957195071 : Int) * (953658560035784373617025 : Int) = (15118471819727946695041 : Int) * 976554432705 * 976554432705 := rfl
  have hBridge8 : (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) = N3.frac (15118471819727946695041) (953658560035784373617025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P03LogY ^ 2) = (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) := pow_two q11EdgeS003G019082P03LogY
  have hBridge10 : (q11EdgeS003G019082P03LogY ^ 2) = N3.frac (15118471819727946695041) (953658560035784373617025) := hBridge9.trans hBridge8
  have hInt11 : (909464649129525748429508627363162834881369850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (867318747692313401526134958902781792011483928716340497678396515206890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (228568190163908051950952997489979114653991681 : Int) * (15118471819727946695041 : Int) * (867318747692313401526134958902781792011483928716340497678396515206890625 : Int) = (3455601741879262332948990533244131746548105830087426195442257953921 : Int) * 909464649129525748429508627363162834881369850625 * 953658560035784373617025 := rfl
  have hBridge15 : (q11EdgeS003G019082P03LogP2 * (q11EdgeS003G019082P03LogY ^ 2)) = N3.frac (3455601741879262332948990533244131746548105830087426195442257953921) (867318747692313401526134958902781792011483928716340497678396515206890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (867318747692313401526134958902781792011483928716340497678396515206890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (867318747692313401526134958902781792011483928716340497678396515206890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3455601741879262332948990533244131746548105830087426195442257953921 : Int) * 867318747692313401526134958902781792011483928716340497678396515206890625 = (3455601741879262332948990533244131746548105830087426195442257953921 : Int) * 867318747692313401526134958902781792011483928716340497678396515206890625 := rfl
  have hBridge19 : (q11EdgeS003G019082P03LogP2 * (q11EdgeS003G019082P03LogY ^ 2)) = q11EdgeS003G019082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P03LogY ^ 2) 2 q11EdgeS003G019082P03LogP2 q11EdgeS003G019082P03LogP3 q11EdgeS003G019082P03LogP2_exact hBridge19
theorem q11EdgeS003G019082P03LogP4_exact : (q11EdgeS003G019082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G019082P03LogP4 := by
  have hBridge1 : q11EdgeS003G019082P03LogP4 = N3.frac (52243417554804433548576440317074445475223050464913635941167008917145439267206386817205761) (827125948016291379680587649560845722958271504322704223890239774481350786037076156090734812890625) := rfl
  have hBridge2 : q11EdgeS003G019082P03LogP3 = N3.frac (3455601741879262332948990533244131746548105830087426195442257953921) (867318747692313401526134958902781792011483928716340497678396515206890625) := rfl
  have hBridge3 : q11EdgeS003G019082P03LogY = N3.frac (-122957195071) (976554432705) := rfl
  have hInt4 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122957195071 : Int) * (-122957195071 : Int) * (953658560035784373617025 : Int) = (15118471819727946695041 : Int) * 976554432705 * 976554432705 := rfl
  have hBridge8 : (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) = N3.frac (15118471819727946695041) (953658560035784373617025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P03LogY ^ 2) = (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) := pow_two q11EdgeS003G019082P03LogY
  have hBridge10 : (q11EdgeS003G019082P03LogY ^ 2) = N3.frac (15118471819727946695041) (953658560035784373617025) := hBridge9.trans hBridge8
  have hInt11 : (867318747692313401526134958902781792011483928716340497678396515206890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (827125948016291379680587649560845722958271504322704223890239774481350786037076156090734812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3455601741879262332948990533244131746548105830087426195442257953921 : Int) * (15118471819727946695041 : Int) * (827125948016291379680587649560845722958271504322704223890239774481350786037076156090734812890625 : Int) = (52243417554804433548576440317074445475223050464913635941167008917145439267206386817205761 : Int) * 867318747692313401526134958902781792011483928716340497678396515206890625 * 953658560035784373617025 := rfl
  have hBridge15 : (q11EdgeS003G019082P03LogP3 * (q11EdgeS003G019082P03LogY ^ 2)) = N3.frac (52243417554804433548576440317074445475223050464913635941167008917145439267206386817205761) (827125948016291379680587649560845722958271504322704223890239774481350786037076156090734812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (827125948016291379680587649560845722958271504322704223890239774481350786037076156090734812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (827125948016291379680587649560845722958271504322704223890239774481350786037076156090734812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52243417554804433548576440317074445475223050464913635941167008917145439267206386817205761 : Int) * 827125948016291379680587649560845722958271504322704223890239774481350786037076156090734812890625 = (52243417554804433548576440317074445475223050464913635941167008917145439267206386817205761 : Int) * 827125948016291379680587649560845722958271504322704223890239774481350786037076156090734812890625 := rfl
  have hBridge19 : (q11EdgeS003G019082P03LogP3 * (q11EdgeS003G019082P03LogY ^ 2)) = q11EdgeS003G019082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P03LogY ^ 2) 3 q11EdgeS003G019082P03LogP3 q11EdgeS003G019082P03LogP4 q11EdgeS003G019082P03LogP3_exact hBridge19
theorem q11EdgeS003G019082P03LogP5_exact : (q11EdgeS003G019082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G019082P03LogP5 := by
  have hBridge1 : q11EdgeS003G019082P03LogP5 = N3.frac (789840636068591139807077929393805751901382479898658029483595206099252227143495168667227476179381223714415331201) (788795740553449477638753446715907722397037326917498168615365896657690162362337888548574784756626866600448981126962890625) := rfl
  have hBridge2 : q11EdgeS003G019082P03LogP4 = N3.frac (52243417554804433548576440317074445475223050464913635941167008917145439267206386817205761) (827125948016291379680587649560845722958271504322704223890239774481350786037076156090734812890625) := rfl
  have hBridge3 : q11EdgeS003G019082P03LogY = N3.frac (-122957195071) (976554432705) := rfl
  have hInt4 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122957195071 : Int) * (-122957195071 : Int) * (953658560035784373617025 : Int) = (15118471819727946695041 : Int) * 976554432705 * 976554432705 := rfl
  have hBridge8 : (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) = N3.frac (15118471819727946695041) (953658560035784373617025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P03LogY ^ 2) = (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) := pow_two q11EdgeS003G019082P03LogY
  have hBridge10 : (q11EdgeS003G019082P03LogY ^ 2) = N3.frac (15118471819727946695041) (953658560035784373617025) := hBridge9.trans hBridge8
  have hInt11 : (827125948016291379680587649560845722958271504322704223890239774481350786037076156090734812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (788795740553449477638753446715907722397037326917498168615365896657690162362337888548574784756626866600448981126962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52243417554804433548576440317074445475223050464913635941167008917145439267206386817205761 : Int) * (15118471819727946695041 : Int) * (788795740553449477638753446715907722397037326917498168615365896657690162362337888548574784756626866600448981126962890625 : Int) = (789840636068591139807077929393805751901382479898658029483595206099252227143495168667227476179381223714415331201 : Int) * 827125948016291379680587649560845722958271504322704223890239774481350786037076156090734812890625 * 953658560035784373617025 := rfl
  have hBridge15 : (q11EdgeS003G019082P03LogP4 * (q11EdgeS003G019082P03LogY ^ 2)) = N3.frac (789840636068591139807077929393805751901382479898658029483595206099252227143495168667227476179381223714415331201) (788795740553449477638753446715907722397037326917498168615365896657690162362337888548574784756626866600448981126962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (788795740553449477638753446715907722397037326917498168615365896657690162362337888548574784756626866600448981126962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (788795740553449477638753446715907722397037326917498168615365896657690162362337888548574784756626866600448981126962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (789840636068591139807077929393805751901382479898658029483595206099252227143495168667227476179381223714415331201 : Int) * 788795740553449477638753446715907722397037326917498168615365896657690162362337888548574784756626866600448981126962890625 = (789840636068591139807077929393805751901382479898658029483595206099252227143495168667227476179381223714415331201 : Int) * 788795740553449477638753446715907722397037326917498168615365896657690162362337888548574784756626866600448981126962890625 := rfl
  have hBridge19 : (q11EdgeS003G019082P03LogP4 * (q11EdgeS003G019082P03LogY ^ 2)) = q11EdgeS003G019082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P03LogY ^ 2) 4 q11EdgeS003G019082P03LogP4 q11EdgeS003G019082P03LogP5 q11EdgeS003G019082P03LogP4_exact hBridge19
theorem q11EdgeS003G019082P03LogP6_exact : (q11EdgeS003G019082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G019082P03LogP6 := by
  have hBridge1 : q11EdgeS003G019082P03LogP6 = N3.frac (11941183398478991978841608951884781566322911135161942772666893975388682379248540480828696327573127917597450804295188818996389359274241) (752241810098562793365208366549601764166407877886109542497737686213500067432007729500290051870790892457306477275716008119134233015147480712890625) := rfl
  have hBridge2 : q11EdgeS003G019082P03LogP5 = N3.frac (789840636068591139807077929393805751901382479898658029483595206099252227143495168667227476179381223714415331201) (788795740553449477638753446715907722397037326917498168615365896657690162362337888548574784756626866600448981126962890625) := rfl
  have hBridge3 : q11EdgeS003G019082P03LogY = N3.frac (-122957195071) (976554432705) := rfl
  have hInt4 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122957195071 : Int) * (-122957195071 : Int) * (953658560035784373617025 : Int) = (15118471819727946695041 : Int) * 976554432705 * 976554432705 := rfl
  have hBridge8 : (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) = N3.frac (15118471819727946695041) (953658560035784373617025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P03LogY ^ 2) = (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) := pow_two q11EdgeS003G019082P03LogY
  have hBridge10 : (q11EdgeS003G019082P03LogY ^ 2) = N3.frac (15118471819727946695041) (953658560035784373617025) := hBridge9.trans hBridge8
  have hInt11 : (788795740553449477638753446715907722397037326917498168615365896657690162362337888548574784756626866600448981126962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (752241810098562793365208366549601764166407877886109542497737686213500067432007729500290051870790892457306477275716008119134233015147480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (789840636068591139807077929393805751901382479898658029483595206099252227143495168667227476179381223714415331201 : Int) * (15118471819727946695041 : Int) * (752241810098562793365208366549601764166407877886109542497737686213500067432007729500290051870790892457306477275716008119134233015147480712890625 : Int) = (11941183398478991978841608951884781566322911135161942772666893975388682379248540480828696327573127917597450804295188818996389359274241 : Int) * 788795740553449477638753446715907722397037326917498168615365896657690162362337888548574784756626866600448981126962890625 * 953658560035784373617025 := rfl
  have hBridge15 : (q11EdgeS003G019082P03LogP5 * (q11EdgeS003G019082P03LogY ^ 2)) = N3.frac (11941183398478991978841608951884781566322911135161942772666893975388682379248540480828696327573127917597450804295188818996389359274241) (752241810098562793365208366549601764166407877886109542497737686213500067432007729500290051870790892457306477275716008119134233015147480712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (752241810098562793365208366549601764166407877886109542497737686213500067432007729500290051870790892457306477275716008119134233015147480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (752241810098562793365208366549601764166407877886109542497737686213500067432007729500290051870790892457306477275716008119134233015147480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11941183398478991978841608951884781566322911135161942772666893975388682379248540480828696327573127917597450804295188818996389359274241 : Int) * 752241810098562793365208366549601764166407877886109542497737686213500067432007729500290051870790892457306477275716008119134233015147480712890625 = (11941183398478991978841608951884781566322911135161942772666893975388682379248540480828696327573127917597450804295188818996389359274241 : Int) * 752241810098562793365208366549601764166407877886109542497737686213500067432007729500290051870790892457306477275716008119134233015147480712890625 := rfl
  have hBridge19 : (q11EdgeS003G019082P03LogP5 * (q11EdgeS003G019082P03LogY ^ 2)) = q11EdgeS003G019082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P03LogY ^ 2) 5 q11EdgeS003G019082P03LogP5 q11EdgeS003G019082P03LogP6 q11EdgeS003G019082P03LogP5_exact hBridge19
def q11EdgeS003G019082P03LogPositive : QI := ⟨((311473073263 : Rat) / 274877906944), ((1245892293063 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G019082P03LogPositive_exact : logPos q11EdgeS003G019082P03LogArgument q11EdgeS003G019082P03LogK = q11EdgeS003G019082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G019082P03LogArgument q11EdgeS003G019082P03LogK q11EdgeS003G019082P03LogDown q11EdgeS003G019082P03LogUp q11EdgeS003G019082P03LogY q11EdgeS003G019082P03LogH0 q11EdgeS003G019082P03LogP6 q11EdgeS003G019082P03LogPositive
    q11EdgeS003G019082P03LogDown_exact q11EdgeS003G019082P03LogUp_exact q11EdgeS003G019082P03LogY_exact q11EdgeS003G019082P03LogH0_exact q11EdgeS003G019082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P03LogDown = N3.frac (426798618817) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G019082P03LogUp = N3.frac (853597237635) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G019082P03LogY = N3.frac (-122957195071) (976554432705) := rfl
  have hBridge7 : q11EdgeS003G019082P03LogH0 = N3.frac (20353772846222055498439415156660359580174930240427434222316635288470292684795687076947966712269960271313692168745454344244) (20245757340871869926061338465708298208190624724215786327794391347547380833966672472746752808753422909411523848925380859375) := rfl
  have hBridge8 : q11EdgeS003G019082P03LogP6 = N3.frac (11941183398478991978841608951884781566322911135161942772666893975388682379248540480828696327573127917597450804295188818996389359274241) (752241810098562793365208366549601764166407877886109542497737686213500067432007729500290051870790892457306477275716008119134233015147480712890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (426798618817 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426798618816 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G019082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (976554432705 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 976554432704 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-122957195071 : Int) * 1 < (0 : Int) * 976554432705 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122957195070 rfl
  have hBridge16 : q11EdgeS003G019082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G019082P03LogY) = N3.frac (122957195071) (976554432705) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-122957195071) (976554432705))
  have hInt18 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20245757340871869926061338465708298208190624724215786327794391347547380833966672472746752808753422909411523848925380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19771084074698218245737380680412762252710563512056094293344747016284892983422913631499744762283064267527321277676903429003018505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-122957195071 : Int) * (20353772846222055498439415156660359580174930240427434222316635288470292684795687076947966712269960271313692168745454344244 : Int) * (19771084074698218245737380680412762252710563512056094293344747016284892983422913631499744762283064267527321277676903429003018505859375 : Int) = (-2502642818283748163304203305492641857792572561876052960093407706692804134832887611699764930357392034293337733425679879149733894021324 : Int) * 976554432705 * 20245757340871869926061338465708298208190624724215786327794391347547380833966672472746752808753422909411523848925380859375 := rfl
  have hBridge22 : (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogH0) = N3.frac (-2502642818283748163304203305492641857792572561876052960093407706692804134832887611699764930357392034293337733425679879149733894021324) (19771084074698218245737380680412762252710563512056094293344747016284892983422913631499744762283064267527321277676903429003018505859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19771084074698218245737380680412762252710563512056094293344747016284892983422913631499744762283064267527321277676903429003018505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19771084074698218245737380680412762252710563512056094293344747016284892983422913631499744762283064267527321277676903429003018505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2502642818283748163304203305492641857792572561876052960093407706692804134832887611699764930357392034293337733425679879149733894021324 : Int) * (19771084074698218245737380680412762252710563512056094293344747016284892983422913631499744762283064267527321277676903429003018505859375 : Int) = (-5005285636567496326608406610985283715585145123752105920186815413385608269665775223399529860714784068586675466851359758299467788042648 : Int) * 1 * 19771084074698218245737380680412762252710563512056094293344747016284892983422913631499744762283064267527321277676903429003018505859375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogH0)) = N3.frac (-5005285636567496326608406610985283715585145123752105920186815413385608269665775223399529860714784068586675466851359758299467788042648) (19771084074698218245737380680412762252710563512056094293344747016284892983422913631499744762283064267527321277676903429003018505859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (752241810098562793365208366549601764166407877886109542497737686213500067432007729500290051870790892457306477275716008119134233015147480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (734605074117784328810581194279966049049193642406712618873365314906123857863543554441330844737635223943325590348308820181468304977852629699486833277587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (122957195071 : Int) * (11941183398478991978841608951884781566322911135161942772666893975388682379248540480828696327573127917597450804295188818996389359274241 : Int) * (734605074117784328810581194279966049049193642406712618873365314906123857863543554441330844737635223943325590348308820181468304977852629699486833277587890625 : Int) = (1468254416505368141437872016508396940166591108622705044674141889435540892350923194293294150084030405381665772196049376284117156892951553622466111 : Int) * 976554432705 * 752241810098562793365208366549601764166407877886109542497737686213500067432007729500290051870790892457306477275716008119134233015147480712890625 := rfl
  have hBridge32 : ((-q11EdgeS003G019082P03LogY) * q11EdgeS003G019082P03LogP6) = N3.frac (1468254416505368141437872016508396940166591108622705044674141889435540892350923194293294150084030405381665772196049376284117156892951553622466111) (734605074117784328810581194279966049049193642406712618873365314906123857863543554441330844737635223943325590348308820181468304977852629699486833277587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (976554432705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-122957195071 : Int) * (-122957195071 : Int) * (953658560035784373617025 : Int) = (15118471819727946695041 : Int) * 976554432705 * 976554432705 := rfl
  have hBridge37 : (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) = N3.frac (15118471819727946695041) (953658560035784373617025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G019082P03LogY ^ 2) = (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogY) := pow_two q11EdgeS003G019082P03LogY
  have hBridge39 : (q11EdgeS003G019082P03LogY ^ 2) = N3.frac (15118471819727946695041) (953658560035784373617025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 953658560035784373617025 - (15118471819727946695041 : Int) * 1) * (953658560035784373617025 : Int) = (938540088216056426921984 : Int) * 1 * 953658560035784373617025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G019082P03LogY ^ 2)) = N3.frac (938540088216056426921984) (953658560035784373617025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (734605074117784328810581194279966049049193642406712618873365314906123857863543554441330844737635223943325590348308820181468304977852629699486833277587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (953658560035784373617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (722959285386792237948740420686467429213171947668548668441922877115857736138967464017301795817950403640149615398735181742773890620133196654496972800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (938540088216056426921984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1468254416505368141437872016508396940166591108622705044674141889435540892350923194293294150084030405381665772196049376284117156892951553622466111 : Int) * 953658560035784373617025 * (722959285386792237948740420686467429213171947668548668441922877115857736138967464017301795817950403640149615398735181742773890620133196654496972800000000000 : Int) = (1468254416505368141437872016508396940166591108622705044674141889435540892350923194293294150084030405381665772196049376284117156892951553622466111 : Int) * 734605074117784328810581194279966049049193642406712618873365314906123857863543554441330844737635223943325590348308820181468304977852629699486833277587890625 * (938540088216056426921984 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G019082P03LogY) * q11EdgeS003G019082P03LogP6) / ((1 : Rat) - (q11EdgeS003G019082P03LogY ^ 2))) = N3.frac (1468254416505368141437872016508396940166591108622705044674141889435540892350923194293294150084030405381665772196049376284117156892951553622466111) (722959285386792237948740420686467429213171947668548668441922877115857736138967464017301795817950403640149615398735181742773890620133196654496972800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (722959285386792237948740420686467429213171947668548668441922877115857736138967464017301795817950403640149615398735181742773890620133196654496972800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (361479642693396118974370210343233714606585973834274334220961438557928868069483732008650897908975201820074807699367590871386945310066598327248486400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1468254416505368141437872016508396940166591108622705044674141889435540892350923194293294150084030405381665772196049376284117156892951553622466111 : Int) * (361479642693396118974370210343233714606585973834274334220961438557928868069483732008650897908975201820074807699367590871386945310066598327248486400000000000 : Int) = (1468254416505368141437872016508396940166591108622705044674141889435540892350923194293294150084030405381665772196049376284117156892951553622466111 : Int) * 1 * 722959285386792237948740420686467429213171947668548668441922877115857736138967464017301795817950403640149615398735181742773890620133196654496972800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G019082P03LogY) * q11EdgeS003G019082P03LogP6) / ((1 : Rat) - (q11EdgeS003G019082P03LogY ^ 2)))) = N3.frac (1468254416505368141437872016508396940166591108622705044674141889435540892350923194293294150084030405381665772196049376284117156892951553622466111) (361479642693396118974370210343233714606585973834274334220961438557928868069483732008650897908975201820074807699367590871386945310066598327248486400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G019082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G019082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G019082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G019082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((853597237635 : Int) * 549755813888 - (426798618817 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G019082P03LogUp - q11EdgeS003G019082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (853597237634 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (426798618817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (853597237634 : Int) = (1 : Int) * 1099511627776 * (426798618817 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G019082P03LogUp - q11EdgeS003G019082P03LogDown) / q11EdgeS003G019082P03LogDown) = N3.frac (1) (853597237634) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19771084074698218245737380680412762252710563512056094293344747016284892983422913631499744762283064267527321277676903429003018505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (361479642693396118974370210343233714606585973834274334220961438557928868069483732008650897908975201820074807699367590871386945310066598327248486400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5566786497478300232205301239285799204941423997047824747002806153792104568270049472933223827798218108029152038570260899419358957775025614239626690560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5005285636567496326608406610985283715585145123752105920186815413385608269665775223399529860714784068586675466851359758299467788042648 : Int) * 361479642693396118974370210343233714606585973834274334220961438557928868069483732008650897908975201820074807699367590871386945310066598327248486400000000000 - (1468254416505368141437872016508396940166591108622705044674141889435540892350923194293294150084030405381665772196049376284117156892951553622466111 : Int) * 19771084074698218245737380680412762252710563512056094293344747016284892983422913631499744762283064267527321277676903429003018505859375) * (5566786497478300232205301239285799204941423997047824747002806153792104568270049472933223827798218108029152038570260899419358957775025614239626690560000000000 : Int) = (-1409298366889796563216812304974372482728097405362682049835804719103527198677599023771973020838256313308126853825263168218512625711956341732837625389814210199 : Int) * 19771084074698218245737380680412762252710563512056094293344747016284892983422913631499744762283064267527321277676903429003018505859375 * 361479642693396118974370210343233714606585973834274334220961438557928868069483732008650897908975201820074807699367590871386945310066598327248486400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P03LogY) * q11EdgeS003G019082P03LogP6) / ((1 : Rat) - (q11EdgeS003G019082P03LogY ^ 2))))) = N3.frac (-1409298366889796563216812304974372482728097405362682049835804719103527198677599023771973020838256313308126853825263168218512625711956341732837625389814210199) (5566786497478300232205301239285799204941423997047824747002806153792104568270049472933223827798218108029152038570260899419358957775025614239626690560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G019082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5566786497478300232205301239285799204941423997047824747002806153792104568270049472933223827798218108029152038570260899419358957775025614239626690560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (271815746947182628525649474574501914303780468605850817724746394228130105872561009420567569716709868556110939383313520479460886610108672570294272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1409298366889796563216812304974372482728097405362682049835804719103527198677599023771973020838256313308126853825263168218512625711956341732837625389814210199 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5566786497478300232205301239285799204941423997047824747002806153792104568270049472933223827798218108029152038570260899419358957775025614239626690560000000000) * (271815746947182628525649474574501914303780468605850817724746394228130105872561009420567569716709868556110939383313520479460886610108672570294272000000000000000000000 : Int) = (308003240435679553059268368783172953348332206832201687401253837943667580427255316319312106119482823904987210034690611375087601929034138215104846441406031653192471973 : Int) * 5566786497478300232205301239285799204941423997047824747002806153792104568270049472933223827798218108029152038570260899419358957775025614239626690560000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P03LogY) * q11EdgeS003G019082P03LogP6) / ((1 : Rat) - (q11EdgeS003G019082P03LogY ^ 2))))) + ((q11EdgeS003G019082P03LogK : Rat) * L2.lo)) = N3.frac (308003240435679553059268368783172953348332206832201687401253837943667580427255316319312106119482823904987210034690611375087601929034138215104846441406031653192471973) (271815746947182628525649474574501914303780468605850817724746394228130105872561009420567569716709868556110939383313520479460886610108672570294272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19771084074698218245737380680412762252710563512056094293344747016284892983422913631499744762283064267527321277676903429003018505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (361479642693396118974370210343233714606585973834274334220961438557928868069483732008650897908975201820074807699367590871386945310066598327248486400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (27833932487391501161026506196428996024707119985239123735014030768960522841350247364666119138991090540145760192851304497096794788875128071198133452800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5005285636567496326608406610985283715585145123752105920186815413385608269665775223399529860714784068586675466851359758299467788042648 : Int) * 361479642693396118974370210343233714606585973834274334220961438557928868069483732008650897908975201820074807699367590871386945310066598327248486400000000000 + (1468254416505368141437872016508396940166591108622705044674141889435540892350923194293294150084030405381665772196049376284117156892951553622466111 : Int) * 19771084074698218245737380680412762252710563512056094293344747016284892983422913631499744762283064267527321277676903429003018505859375) * (27833932487391501161026506196428996024707119985239123735014030768960522841350247364666119138991090540145760192851304497096794788875128071198133452800000000000 : Int) = (-7046491834222871635942234831090430123098193898027755218451127018637818142414921821437822932270114267427693586697539312174371524612027666502673587691211269901 : Int) * 19771084074698218245737380680412762252710563512056094293344747016284892983422913631499744762283064267527321277676903429003018505859375 * 361479642693396118974370210343233714606585973834274334220961438557928868069483732008650897908975201820074807699367590871386945310066598327248486400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P03LogY) * q11EdgeS003G019082P03LogP6) / ((1 : Rat) - (q11EdgeS003G019082P03LogY ^ 2))))) = N3.frac (-7046491834222871635942234831090430123098193898027755218451127018637818142414921821437822932270114267427693586697539312174371524612027666502673587691211269901) (27833932487391501161026506196428996024707119985239123735014030768960522841350247364666119138991090540145760192851304497096794788875128071198133452800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (27833932487391501161026506196428996024707119985239123735014030768960522841350247364666119138991090540145760192851304497096794788875128071198133452800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (853597237634 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (27833932487391501161026506196428996024707119985239123735014030768960522841350247364666119138991090540145760192851304497096794788875128071198133452800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7046491834222871635942234831090430123098193898027755218451127018637818142414921821437822932270114267427693586697539312174371524612027666502673587691211269901 : Int) * 853597237634 + (1 : Int) * 27833932487391501161026506196428996024707119985239123735014030768960522841350247364666119138991090540145760192851304497096794788875128071198133452800000000000) * (27833932487391501161026506196428996024707119985239123735014030768960522841350247364666119138991090540145760192851304497096794788875128071198133452800000000000 : Int) = (-7046491834190263830691433448011423707190197082031691797918130477182173501561800338641280999143333851740134013453240032939514346340494269113381248491211269901 : Int) * 27833932487391501161026506196428996024707119985239123735014030768960522841350247364666119138991090540145760192851304497096794788875128071198133452800000000000 * 853597237634 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P03LogY) * q11EdgeS003G019082P03LogP6) / ((1 : Rat) - (q11EdgeS003G019082P03LogY ^ 2))))) + ((q11EdgeS003G019082P03LogUp - q11EdgeS003G019082P03LogDown) / q11EdgeS003G019082P03LogDown)) = N3.frac (-7046491834190263830691433448011423707190197082031691797918130477182173501561800338641280999143333851740134013453240032939514346340494269113381248491211269901) (27833932487391501161026506196428996024707119985239123735014030768960522841350247364666119138991090540145760192851304497096794788875128071198133452800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G019082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (27833932487391501161026506196428996024707119985239123735014030768960522841350247364666119138991090540145760192851304497096794788875128071198133452800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (271815746947182628525649474574501914303780468605850817724746394228130105872561009420567569716709868556110939383313520479460886610108672570294272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7046491834190263830691433448011423707190197082031691797918130477182173501561800338641280999143333851740134013453240032939514346340494269113381248491211269901 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 27833932487391501161026506196428996024707119985239123735014030768960522841350247364666119138991090540145760192851304497096794788875128071198133452800000000000) * (271815746947182628525649474574501914303780468605850817724746394228130105872561009420567569716709868556110939383313520479460886610108672570294272000000000000000000000 : Int) = (308003240438206105651536883840157540348062118523359660480456058239624032959444992508340476732086810326176980483431412051194440821660994157927116637066285923079154267 : Int) * 27833932487391501161026506196428996024707119985239123735014030768960522841350247364666119138991090540145760192851304497096794788875128071198133452800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P03LogY) * q11EdgeS003G019082P03LogP6) / ((1 : Rat) - (q11EdgeS003G019082P03LogY ^ 2))))) + ((q11EdgeS003G019082P03LogUp - q11EdgeS003G019082P03LogDown) / q11EdgeS003G019082P03LogDown)) + ((q11EdgeS003G019082P03LogK : Rat) * L2.hi)) = N3.frac (308003240438206105651536883840157540348062118523359660480456058239624032959444992508340476732086810326176980483431412051194440821660994157927116637066285923079154267) (271815746947182628525649474574501914303780468605850817724746394228130105872561009420567569716709868556110939383313520479460886610108672570294272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (271815746947182628525649474574501914303780468605850817724746394228130105872561009420567569716709868556110939383313520479460886610108672570294272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1245892293052 : Int) * 271815746947182628525649474574501914303780468605850817724746394228130105872561009420567569716709868556110939383313520479460886610108672570294272000000000000000000000 ≤ (308003240435679553059268368783172953348332206832201687401253837943667580427255316319312106119482823904987210034690611375087601929034138215104846441406031653192471973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49195028074194889209596311461408125125812929972948150755458739250323087437927498356878282675081474125218725576904404175385792847511740795868725146235166062488322048 rfl
  have hInt115 : (308003240435679553059268368783172953348332206832201687401253837943667580427255316319312106119482823904987210034690611375087601929034138215104846441406031653192471973 : Int) * 1099511627776 < ((1245892293052 : Int)+1) * 271815746947182628525649474574501914303780468605850817724746394228130105872561009420567569716709868556110939383313520479460886610108672570294272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222620718872987739316053163113093789177967538632902666969287654977807018434633511063689287041628394430892213806409116304075093762596931774425546853764833937511677951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P03LogY) * q11EdgeS003G019082P03LogP6) / ((1 : Rat) - (q11EdgeS003G019082P03LogY ^ 2))))) + ((q11EdgeS003G019082P03LogK : Rat) * L2.lo))) = N3.frac (1245892293052) 1099511627776 := root129_rdn_cert (1245892293052 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (271815746947182628525649474574501914303780468605850817724746394228130105872561009420567569716709868556110939383313520479460886610108672570294272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1245892293063 : Int)-1) * 271815746947182628525649474574501914303780468605850817724746394228130105872561009420567569716709868556110939383313520479460886610108672570294272000000000000000000000 < (308003240438206105651536883840157540348062118523359660480456058239624032959444992508340476732086810326176980483431412051194440821660994157927116637066285923079154267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109011511989196026732590215932512257989844210588860182588418391447369932893249448260413997536948033258889052635560980698716589011998501387022188495395634202586120191 rfl
  have hInt119 : (308003240438206105651536883840157540348062118523359660480456058239624032959444992508340476732086810326176980483431412051194440821660994157927116637066285923079154267 : Int) * 1099511627776 ≤ (1245892293063 : Int) * 271815746947182628525649474574501914303780468605850817724746394228130105872561009420567569716709868556110939383313520479460886610108672570294272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162804234957986601793059258641989656313936258016990635136328002780760172979311561160153572179761835297221886747752539780744297598110171183272083504604365797413879808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P03LogY) * q11EdgeS003G019082P03LogP6) / ((1 : Rat) - (q11EdgeS003G019082P03LogY ^ 2))))) + ((q11EdgeS003G019082P03LogUp - q11EdgeS003G019082P03LogDown) / q11EdgeS003G019082P03LogDown)) + ((q11EdgeS003G019082P03LogK : Rat) * L2.hi))) = N3.frac (1245892293063) 1099511627776 := root129_rup_cert (1245892293063 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G019082P03LogPositive.lo = N3.frac (311473073263) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G019082P03LogPositive.hi = N3.frac (1245892293063) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1245892293052 : Int) * 274877906944 = (311473073263 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P03LogY) * q11EdgeS003G019082P03LogP6) / ((1 : Rat) - (q11EdgeS003G019082P03LogY ^ 2))))) + ((q11EdgeS003G019082P03LogK : Rat) * L2.lo))) = q11EdgeS003G019082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1245892293063 : Int) * 1099511627776 = (1245892293063 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G019082P03LogY * q11EdgeS003G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P03LogY) * q11EdgeS003G019082P03LogP6) / ((1 : Rat) - (q11EdgeS003G019082P03LogY ^ 2))))) + ((q11EdgeS003G019082P03LogUp - q11EdgeS003G019082P03LogDown) / q11EdgeS003G019082P03LogDown)) + ((q11EdgeS003G019082P03LogK : Rat) * L2.hi))) = q11EdgeS003G019082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G019082P03LogValue : QI := ⟨((311473073263 : Rat) / 274877906944), ((1245892293063 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G019082P03LogValue_exact : logI q11EdgeS003G019082P03LogArgument = q11EdgeS003G019082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G019082P03LogArgument q11EdgeS003G019082P03LogK q11EdgeS003G019082P03LogPositive q11EdgeS003G019082P03LogValue q11EdgeS003G019082P03LogK_exact q11EdgeS003G019082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P03LogArgument = N3.frac (314289182679604478884225387484721339456321) (101208332104689731493722183324043376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (101208332104689731493722183324043376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101208332104689731493722183324043376562499 rfl
  have hInt7 : (0 : Int) * 101208332104689731493722183324043376562500 < (314289182679604478884225387484721339456321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314289182679604478884225387484721339456320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G019082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082P03LogPositive.lo = N3.frac (311473073263) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G019082P03LogPositive.hi = N3.frac (1245892293063) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G019082P03LogValue.lo = N3.frac (311473073263) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G019082P03LogValue.hi = N3.frac (1245892293063) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (311473073263 : Int) * 274877906944 = (311473073263 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G019082P03LogPositive.lo = q11EdgeS003G019082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1245892293063 : Int) * 1099511627776 = (1245892293063 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G019082P03LogPositive.hi = q11EdgeS003G019082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G019082P03AtanMagnitude : Rat := ((184107043907985572213 : Rat) / 32025250681250000000)
def q11EdgeS003G019082P03AtanReduced : Rat := ((32025250681250000000 : Rat) / 184107043907985572213)
def q11EdgeS003G019082P03AtanRatio : Rat := ((-3294473010763857189 : Rat) / 45203142724305428756)
def q11EdgeS003G019082P03AtanDown : Rat := ((-80134060697 : Rat) / 1099511627776)
def q11EdgeS003G019082P03AtanUp : Rat := ((-10016757587 : Rat) / 137438953472)
def q11EdgeS003G019082P03AtanIndex : Nat := 1
theorem q11EdgeS003G019082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G019082P03AtanArgument = q11EdgeS003G019082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G019082P03AtanArgument = N3.frac (184107043907985572213) (32025250681250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32025250681250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32025250681249999999 rfl
  have hInt5 : (0 : Int) * 32025250681250000000 ≤ (184107043907985572213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 184107043907985572213 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G019082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G019082P03AtanMagnitude = N3.frac (184107043907985572213) (32025250681250000000) := rfl
  have hInt8 : (32025250681250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32025250681250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (184107043907985572213 : Int) * 32025250681250000000 = (184107043907985572213 : Int) * 32025250681250000000 := rfl
  have hBridge11 : q11EdgeS003G019082P03AtanArgument = q11EdgeS003G019082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G019082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G019082P03AtanMagnitude = q11EdgeS003G019082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G019082P03AtanMagnitude = N3.frac (184107043907985572213) (32025250681250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32025250681250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32025250681249999999 rfl
  have hInt5 : (1 : Int) * 32025250681250000000 < (184107043907985572213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152081793226735572212 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G019082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32025250681250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (184107043907985572213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (184107043907985572213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32025250681250000000 * (184107043907985572213 : Int) = (32025250681250000000 : Int) * 1 * (184107043907985572213 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G019082P03AtanMagnitude) = N3.frac (32025250681250000000) (184107043907985572213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G019082P03AtanReduced = N3.frac (32025250681250000000) (184107043907985572213) := rfl
  have hInt14 : (184107043907985572213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (184107043907985572213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32025250681250000000 : Int) * 184107043907985572213 = (32025250681250000000 : Int) * 184107043907985572213 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G019082P03AtanMagnitude) = q11EdgeS003G019082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G019082P03AtanIndex_exact : atIdx q11EdgeS003G019082P03AtanReduced = q11EdgeS003G019082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G019082P03AtanReduced = N3.frac (32025250681250000000) (184107043907985572213) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (184107043907985572213 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184107043907985572212 rfl
  have hInt12 : (1 : Int) * 184107043907985572213 ≤ (32025250681250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72094961542014427787 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G019082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (184107043907985572213 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184107043907985572212 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (32025250681250000000 : Int) * 8 < (3 : Int) * 184107043907985572213 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296119126273956716638 rfl
  have hBridge25 : q11EdgeS003G019082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G019082P03AtanIndex]
theorem q11EdgeS003G019082P03AtanRatio_exact : (q11EdgeS003G019082P03AtanReduced - (q11EdgeS003G019082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G019082P03AtanReduced * ((q11EdgeS003G019082P03AtanIndex : Rat) / 4)) = q11EdgeS003G019082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G019082P03AtanReduced = N3.frac (32025250681250000000) (184107043907985572213) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G019082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G019082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G019082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G019082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (184107043907985572213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (736428175631942288852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32025250681250000000 : Int) * 4 - (1 : Int) * 184107043907985572213) * (736428175631942288852 : Int) = (-56006041182985572213 : Int) * 184107043907985572213 * 4 := rfl
  have hBridge16 : (q11EdgeS003G019082P03AtanReduced - ((q11EdgeS003G019082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-56006041182985572213) (736428175631942288852) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (184107043907985572213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (184107043907985572213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32025250681250000000 : Int) * (1 : Int) * (184107043907985572213 : Int) = (8006312670312500000 : Int) * 184107043907985572213 * 4 := rfl
  have hBridge22 : (q11EdgeS003G019082P03AtanReduced * ((q11EdgeS003G019082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (8006312670312500000) (184107043907985572213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (184107043907985572213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (184107043907985572213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 184107043907985572213 + (8006312670312500000 : Int) * 1) * (184107043907985572213 : Int) = (192113356578298072213 : Int) * 1 * 184107043907985572213 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G019082P03AtanReduced * ((q11EdgeS003G019082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (192113356578298072213) (184107043907985572213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (736428175631942288852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (184107043907985572213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45203142724305428756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (192113356578298072213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-56006041182985572213 : Int) * 184107043907985572213 * (45203142724305428756 : Int) = (-3294473010763857189 : Int) * 736428175631942288852 * (192113356578298072213 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082P03AtanReduced - ((q11EdgeS003G019082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082P03AtanReduced * ((q11EdgeS003G019082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3294473010763857189) (45203142724305428756) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G019082P03AtanRatio = N3.frac (-3294473010763857189) (45203142724305428756) := rfl
  have hInt35 : (45203142724305428756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (45203142724305428756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3294473010763857189 : Int) * 45203142724305428756 = (-3294473010763857189 : Int) * 45203142724305428756 := rfl
  have hBridge38 : ((q11EdgeS003G019082P03AtanReduced - ((q11EdgeS003G019082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082P03AtanReduced * ((q11EdgeS003G019082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G019082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G019082P03AtanDown_exact : rdn q11EdgeS003G019082P03AtanRatio = q11EdgeS003G019082P03AtanDown := by
  have hBridge1 : q11EdgeS003G019082P03AtanRatio = N3.frac (-3294473010763857189) (45203142724305428756) := rfl
  have hInt2 : 0 < (45203142724305428756 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-80134060697 : Int) * 45203142724305428756 ≤ (-3294473010763857189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35576978074123521268 rfl
  have hInt4 : (-3294473010763857189 : Int) * 1099511627776 < ((-80134060697 : Int)+1) * 45203142724305428756 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9626164650181907487 rfl
  have hBridge5 : (rdn q11EdgeS003G019082P03AtanRatio) = N3.frac (-80134060697) 1099511627776 := root129_rdn_cert (-80134060697 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082P03AtanDown = N3.frac (-80134060697) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-80134060697 : Int) * 1099511627776 = (-80134060697 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G019082P03AtanRatio) = q11EdgeS003G019082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G019082P03AtanUp_exact : rup q11EdgeS003G019082P03AtanRatio = q11EdgeS003G019082P03AtanUp := by
  have hBridge1 : q11EdgeS003G019082P03AtanRatio = N3.frac (-3294473010763857189) (45203142724305428756) := rfl
  have hInt2 : 0 < (45203142724305428756 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-80134060696 : Int)-1) * 45203142724305428756 < (-3294473010763857189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35576978074123521267 rfl
  have hInt4 : (-3294473010763857189 : Int) * 1099511627776 ≤ (-80134060696 : Int) * 45203142724305428756 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9626164650181907488 rfl
  have hBridge5 : (rup q11EdgeS003G019082P03AtanRatio) = N3.frac (-80134060696) 1099511627776 := root129_rup_cert (-80134060696 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082P03AtanUp = N3.frac (-10016757587) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-80134060696 : Int) * 137438953472 = (-10016757587 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G019082P03AtanRatio) = q11EdgeS003G019082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G019082P03AtanH0 : Rat := ((8931703947924782043466816337875814004551839304772342012650366716726054882313817721373332046278310766584012924504144165525173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G019082P03AtanH1 : Rat := ((2459232129473950599938492233846925307638923519859629108273437208196109962020546275427966395906506363 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G019082P03AtanH2 : Rat := ((1219798557029710541164979110426901850463628531797168748377267342149848502613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G019082P03AtanH3 : Rat := ((144093502903961713661314139689741293961650923915359 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G019082P03AtanH4 : Rat := ((13240390806606806600635655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G019082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082P03AtanP1 : Rat := ((6421467683790480125809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G019082P03AtanP2 : Rat := ((41235247213965473653497394290393012467904481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G019082P03AtanP3 : Rat := ((264790807417590718749182101715866342043188246248071162715474850129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G019082P03AtanP4 : Rat := ((1700345612796847356929138850606978766657966574397163043467301639029555350708147339879361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G019082P03AtanP5 : Rat := ((10918714403849875960726864349256393890887164503466778762708787943173939101629934126134839206659708966162528049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G019082P03AtanP6 : Rat := ((70114171692859616000993926992059174925336826216982806104168905610189502439876712340220250430954129675376366886458020963115011316641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G019082P03AtanH6_exact : hsum (-q11EdgeS003G019082P03AtanDown ^ 2) 6 0 = q11EdgeS003G019082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G019082P03AtanDown = N3.frac (-80134060697) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80134060697 : Int) * (-80134060697 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6421467683790480125809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P03AtanDown ^ 2) = (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) := pow_two q11EdgeS003G019082P03AtanDown
  have hBridge8 : (q11EdgeS003G019082P03AtanDown ^ 2) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P03AtanDown ^ 2)) = N3.frac (-6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G019082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G019082P03AtanH5_exact : hsum (-q11EdgeS003G019082P03AtanDown ^ 2) 5 1 = q11EdgeS003G019082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G019082P03AtanDown = N3.frac (-80134060697) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80134060697 : Int) * (-80134060697 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6421467683790480125809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P03AtanDown ^ 2) = (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) := pow_two q11EdgeS003G019082P03AtanDown
  have hBridge8 : (q11EdgeS003G019082P03AtanDown ^ 2) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P03AtanDown ^ 2)) = N3.frac (-6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6421467683790480125809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P03AtanDown ^ 2)) * q11EdgeS003G019082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082P03AtanDown ^ 2)) * q11EdgeS003G019082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082P03AtanDown ^ 2)) * q11EdgeS003G019082P03AtanH6)) = q11EdgeS003G019082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P03AtanDown ^ 2) 5 0 q11EdgeS003G019082P03AtanH6 q11EdgeS003G019082P03AtanH5 q11EdgeS003G019082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6580d4f6d113e5d3 : q11EdgeS003G019082P03AtanH4 = N3.frac (13240390806606806600635655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G019082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P03AtanH4_exact : hsum (-q11EdgeS003G019082P03AtanDown ^ 2) 4 2 = q11EdgeS003G019082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G019082P03AtanDown = N3.frac (-80134060697) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80134060697 : Int) * (-80134060697 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6421467683790480125809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P03AtanDown ^ 2) = (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) := pow_two q11EdgeS003G019082P03AtanDown
  have hBridge8 : (q11EdgeS003G019082P03AtanDown ^ 2) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P03AtanDown ^ 2)) = N3.frac (-6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P03AtanH4 = N3.frac (13240390806606806600635655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6580d4f6d113e5d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6421467683790480125809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6421467683790480125809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P03AtanDown ^ 2)) * q11EdgeS003G019082P03AtanH5) = N3.frac (-6421467683790480125809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6421467683790480125809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13240390806606806600635655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082P03AtanDown ^ 2)) * q11EdgeS003G019082P03AtanH5)) = N3.frac (13240390806606806600635655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13240390806606806600635655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13240390806606806600635655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082P03AtanDown ^ 2)) * q11EdgeS003G019082P03AtanH5)) = q11EdgeS003G019082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P03AtanDown ^ 2) 4 1 q11EdgeS003G019082P03AtanH5 q11EdgeS003G019082P03AtanH4 q11EdgeS003G019082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_39978f96b38e7677 : q11EdgeS003G019082P03AtanH3 = N3.frac (144093502903961713661314139689741293961650923915359) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G019082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P03AtanH3_exact : hsum (-q11EdgeS003G019082P03AtanDown ^ 2) 3 3 = q11EdgeS003G019082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G019082P03AtanDown = N3.frac (-80134060697) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80134060697 : Int) * (-80134060697 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6421467683790480125809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P03AtanDown ^ 2) = (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) := pow_two q11EdgeS003G019082P03AtanDown
  have hBridge8 : (q11EdgeS003G019082P03AtanDown ^ 2) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P03AtanDown ^ 2)) = N3.frac (-6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P03AtanH3 = N3.frac (144093502903961713661314139689741293961650923915359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39978f96b38e7677
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P03AtanH4 = N3.frac (13240390806606806600635655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6580d4f6d113e5d3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6421467683790480125809 : Int) * (13240390806606806600635655 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-85022741685382177264379821310103569183771119895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P03AtanDown ^ 2)) * q11EdgeS003G019082P03AtanH4) = N3.frac (-85022741685382177264379821310103569183771119895) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-85022741685382177264379821310103569183771119895 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144093502903961713661314139689741293961650923915359 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082P03AtanDown ^ 2)) * q11EdgeS003G019082P03AtanH4)) = N3.frac (144093502903961713661314139689741293961650923915359) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144093502903961713661314139689741293961650923915359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144093502903961713661314139689741293961650923915359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082P03AtanDown ^ 2)) * q11EdgeS003G019082P03AtanH4)) = q11EdgeS003G019082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P03AtanDown ^ 2) 3 2 q11EdgeS003G019082P03AtanH4 q11EdgeS003G019082P03AtanH3 q11EdgeS003G019082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a4707d33b3217b6b : q11EdgeS003G019082P03AtanH2 = N3.frac (1219798557029710541164979110426901850463628531797168748377267342149848502613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G019082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P03AtanH2_exact : hsum (-q11EdgeS003G019082P03AtanDown ^ 2) 2 4 = q11EdgeS003G019082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G019082P03AtanDown = N3.frac (-80134060697) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80134060697 : Int) * (-80134060697 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6421467683790480125809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P03AtanDown ^ 2) = (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) := pow_two q11EdgeS003G019082P03AtanDown
  have hBridge8 : (q11EdgeS003G019082P03AtanDown ^ 2) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P03AtanDown ^ 2)) = N3.frac (-6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P03AtanH2 = N3.frac (1219798557029710541164979110426901850463628531797168748377267342149848502613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a4707d33b3217b6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P03AtanH3 = N3.frac (144093502903961713661314139689741293961650923915359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39978f96b38e7677
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6421467683790480125809 : Int) * (144093502903961713661314139689741293961650923915359 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-925291772341959847249211517588136200963561747527037920201151069187400431 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P03AtanDown ^ 2)) * q11EdgeS003G019082P03AtanH3) = N3.frac (-925291772341959847249211517588136200963561747527037920201151069187400431) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-925291772341959847249211517588136200963561747527037920201151069187400431 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219798557029710541164979110426901850463628531797168748377267342149848502613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082P03AtanDown ^ 2)) * q11EdgeS003G019082P03AtanH3)) = N3.frac (1219798557029710541164979110426901850463628531797168748377267342149848502613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219798557029710541164979110426901850463628531797168748377267342149848502613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219798557029710541164979110426901850463628531797168748377267342149848502613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082P03AtanDown ^ 2)) * q11EdgeS003G019082P03AtanH3)) = q11EdgeS003G019082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P03AtanDown ^ 2) 2 3 q11EdgeS003G019082P03AtanH3 q11EdgeS003G019082P03AtanH2 q11EdgeS003G019082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_252d2230500ca7b1 : q11EdgeS003G019082P03AtanH1 = N3.frac (2459232129473950599938492233846925307638923519859629108273437208196109962020546275427966395906506363) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G019082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P03AtanH1_exact : hsum (-q11EdgeS003G019082P03AtanDown ^ 2) 1 5 = q11EdgeS003G019082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G019082P03AtanDown = N3.frac (-80134060697) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80134060697 : Int) * (-80134060697 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6421467683790480125809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P03AtanDown ^ 2) = (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) := pow_two q11EdgeS003G019082P03AtanDown
  have hBridge8 : (q11EdgeS003G019082P03AtanDown ^ 2) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P03AtanDown ^ 2)) = N3.frac (-6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P03AtanH1 = N3.frac (2459232129473950599938492233846925307638923519859629108273437208196109962020546275427966395906506363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_252d2230500ca7b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P03AtanH2 = N3.frac (1219798557029710541164979110426901850463628531797168748377267342149848502613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a4707d33b3217b6b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6421467683790480125809 : Int) * (1219798557029710541164979110426901850463628531797168748377267342149848502613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7832897014700545227757836778907384727200203462304841015395848838553821256093559848554814505238917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P03AtanDown ^ 2)) * q11EdgeS003G019082P03AtanH2) = N3.frac (-7832897014700545227757836778907384727200203462304841015395848838553821256093559848554814505238917) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7832897014700545227757836778907384727200203462304841015395848838553821256093559848554814505238917 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459232129473950599938492233846925307638923519859629108273437208196109962020546275427966395906506363 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082P03AtanDown ^ 2)) * q11EdgeS003G019082P03AtanH2)) = N3.frac (2459232129473950599938492233846925307638923519859629108273437208196109962020546275427966395906506363) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459232129473950599938492233846925307638923519859629108273437208196109962020546275427966395906506363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459232129473950599938492233846925307638923519859629108273437208196109962020546275427966395906506363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082P03AtanDown ^ 2)) * q11EdgeS003G019082P03AtanH2)) = q11EdgeS003G019082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P03AtanDown ^ 2) 1 4 q11EdgeS003G019082P03AtanH2 q11EdgeS003G019082P03AtanH1 q11EdgeS003G019082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2f21fe2089573875 : q11EdgeS003G019082P03AtanH0 = N3.frac (8931703947924782043466816337875814004551839304772342012650366716726054882313817721373332046278310766584012924504144165525173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G019082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P03AtanH0_exact : hsum (-q11EdgeS003G019082P03AtanDown ^ 2) 0 6 = q11EdgeS003G019082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G019082P03AtanDown = N3.frac (-80134060697) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80134060697 : Int) * (-80134060697 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6421467683790480125809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P03AtanDown ^ 2) = (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) := pow_two q11EdgeS003G019082P03AtanDown
  have hBridge8 : (q11EdgeS003G019082P03AtanDown ^ 2) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P03AtanDown ^ 2)) = N3.frac (-6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P03AtanH0 = N3.frac (8931703947924782043466816337875814004551839304772342012650366716726054882313817721373332046278310766584012924504144165525173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f21fe2089573875
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P03AtanH1 = N3.frac (2459232129473950599938492233846925307638923519859629108273437208196109962020546275427966395906506363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_252d2230500ca7b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6421467683790480125809 : Int) * (2459232129473950599938492233846925307638923519859629108273437208196109962020546275427966395906506363 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-15791879646356219690943593114622140000591267380917459307867953687289127974537018018389102837366819341391566381425899022667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P03AtanDown ^ 2)) * q11EdgeS003G019082P03AtanH1) = N3.frac (-15791879646356219690943593114622140000591267380917459307867953687289127974537018018389102837366819341391566381425899022667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-15791879646356219690943593114622140000591267380917459307867953687289127974537018018389102837366819341391566381425899022667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8931703947924782043466816337875814004551839304772342012650366716726054882313817721373332046278310766584012924504144165525173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082P03AtanDown ^ 2)) * q11EdgeS003G019082P03AtanH1)) = N3.frac (8931703947924782043466816337875814004551839304772342012650366716726054882313817721373332046278310766584012924504144165525173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8931703947924782043466816337875814004551839304772342012650366716726054882313817721373332046278310766584012924504144165525173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8931703947924782043466816337875814004551839304772342012650366716726054882313817721373332046278310766584012924504144165525173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082P03AtanDown ^ 2)) * q11EdgeS003G019082P03AtanH1)) = q11EdgeS003G019082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P03AtanDown ^ 2) 0 5 q11EdgeS003G019082P03AtanH1 q11EdgeS003G019082P03AtanH0 q11EdgeS003G019082P03AtanH1_exact hBridge33
theorem q11EdgeS003G019082P03AtanP0_exact : (q11EdgeS003G019082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G019082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G019082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0d01166cbca97392 : q11EdgeS003G019082P03AtanP1 = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G019082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P03AtanP1_exact : (q11EdgeS003G019082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G019082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G019082P03AtanP1 = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d01166cbca97392
  have hBridge2 : q11EdgeS003G019082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082P03AtanDown = N3.frac (-80134060697) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80134060697 : Int) * (-80134060697 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6421467683790480125809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P03AtanDown ^ 2) = (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) := pow_two q11EdgeS003G019082P03AtanDown
  have hBridge10 : (q11EdgeS003G019082P03AtanDown ^ 2) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6421467683790480125809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6421467683790480125809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P03AtanP0 * (q11EdgeS003G019082P03AtanDown ^ 2)) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6421467683790480125809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6421467683790480125809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P03AtanP0 * (q11EdgeS003G019082P03AtanDown ^ 2)) = q11EdgeS003G019082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P03AtanDown ^ 2) 0 q11EdgeS003G019082P03AtanP0 q11EdgeS003G019082P03AtanP1 q11EdgeS003G019082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c10371f4e4f1947d : q11EdgeS003G019082P03AtanP2 = N3.frac (41235247213965473653497394290393012467904481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G019082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P03AtanP2_exact : (q11EdgeS003G019082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G019082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G019082P03AtanP2 = N3.frac (41235247213965473653497394290393012467904481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c10371f4e4f1947d
  have hBridge2 : q11EdgeS003G019082P03AtanP1 = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d01166cbca97392
  have hBridge3 : q11EdgeS003G019082P03AtanDown = N3.frac (-80134060697) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80134060697 : Int) * (-80134060697 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6421467683790480125809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P03AtanDown ^ 2) = (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) := pow_two q11EdgeS003G019082P03AtanDown
  have hBridge10 : (q11EdgeS003G019082P03AtanDown ^ 2) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6421467683790480125809 : Int) * (6421467683790480125809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (41235247213965473653497394290393012467904481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P03AtanP1 * (q11EdgeS003G019082P03AtanDown ^ 2)) = N3.frac (41235247213965473653497394290393012467904481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41235247213965473653497394290393012467904481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (41235247213965473653497394290393012467904481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P03AtanP1 * (q11EdgeS003G019082P03AtanDown ^ 2)) = q11EdgeS003G019082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P03AtanDown ^ 2) 1 q11EdgeS003G019082P03AtanP1 q11EdgeS003G019082P03AtanP2 q11EdgeS003G019082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_28b1904a43482b64 : q11EdgeS003G019082P03AtanP3 = N3.frac (264790807417590718749182101715866342043188246248071162715474850129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G019082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P03AtanP3_exact : (q11EdgeS003G019082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G019082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G019082P03AtanP3 = N3.frac (264790807417590718749182101715866342043188246248071162715474850129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_28b1904a43482b64
  have hBridge2 : q11EdgeS003G019082P03AtanP2 = N3.frac (41235247213965473653497394290393012467904481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c10371f4e4f1947d
  have hBridge3 : q11EdgeS003G019082P03AtanDown = N3.frac (-80134060697) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80134060697 : Int) * (-80134060697 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6421467683790480125809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P03AtanDown ^ 2) = (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) := pow_two q11EdgeS003G019082P03AtanDown
  have hBridge10 : (q11EdgeS003G019082P03AtanDown ^ 2) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41235247213965473653497394290393012467904481 : Int) * (6421467683790480125809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (264790807417590718749182101715866342043188246248071162715474850129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P03AtanP2 * (q11EdgeS003G019082P03AtanDown ^ 2)) = N3.frac (264790807417590718749182101715866342043188246248071162715474850129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (264790807417590718749182101715866342043188246248071162715474850129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (264790807417590718749182101715866342043188246248071162715474850129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P03AtanP2 * (q11EdgeS003G019082P03AtanDown ^ 2)) = q11EdgeS003G019082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P03AtanDown ^ 2) 2 q11EdgeS003G019082P03AtanP2 q11EdgeS003G019082P03AtanP3 q11EdgeS003G019082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6a9e428ea661fe03 : q11EdgeS003G019082P03AtanP4 = N3.frac (1700345612796847356929138850606978766657966574397163043467301639029555350708147339879361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G019082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P03AtanP4_exact : (q11EdgeS003G019082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G019082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G019082P03AtanP4 = N3.frac (1700345612796847356929138850606978766657966574397163043467301639029555350708147339879361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a9e428ea661fe03
  have hBridge2 : q11EdgeS003G019082P03AtanP3 = N3.frac (264790807417590718749182101715866342043188246248071162715474850129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_28b1904a43482b64
  have hBridge3 : q11EdgeS003G019082P03AtanDown = N3.frac (-80134060697) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80134060697 : Int) * (-80134060697 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6421467683790480125809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P03AtanDown ^ 2) = (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) := pow_two q11EdgeS003G019082P03AtanDown
  have hBridge10 : (q11EdgeS003G019082P03AtanDown ^ 2) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (264790807417590718749182101715866342043188246248071162715474850129 : Int) * (6421467683790480125809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1700345612796847356929138850606978766657966574397163043467301639029555350708147339879361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P03AtanP3 * (q11EdgeS003G019082P03AtanDown ^ 2)) = N3.frac (1700345612796847356929138850606978766657966574397163043467301639029555350708147339879361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1700345612796847356929138850606978766657966574397163043467301639029555350708147339879361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1700345612796847356929138850606978766657966574397163043467301639029555350708147339879361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P03AtanP3 * (q11EdgeS003G019082P03AtanDown ^ 2)) = q11EdgeS003G019082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P03AtanDown ^ 2) 3 q11EdgeS003G019082P03AtanP3 q11EdgeS003G019082P03AtanP4 q11EdgeS003G019082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c45ee72052583732 : q11EdgeS003G019082P03AtanP5 = N3.frac (10918714403849875960726864349256393890887164503466778762708787943173939101629934126134839206659708966162528049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G019082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P03AtanP5_exact : (q11EdgeS003G019082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G019082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G019082P03AtanP5 = N3.frac (10918714403849875960726864349256393890887164503466778762708787943173939101629934126134839206659708966162528049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c45ee72052583732
  have hBridge2 : q11EdgeS003G019082P03AtanP4 = N3.frac (1700345612796847356929138850606978766657966574397163043467301639029555350708147339879361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a9e428ea661fe03
  have hBridge3 : q11EdgeS003G019082P03AtanDown = N3.frac (-80134060697) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80134060697 : Int) * (-80134060697 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6421467683790480125809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P03AtanDown ^ 2) = (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) := pow_two q11EdgeS003G019082P03AtanDown
  have hBridge10 : (q11EdgeS003G019082P03AtanDown ^ 2) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1700345612796847356929138850606978766657966574397163043467301639029555350708147339879361 : Int) * (6421467683790480125809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10918714403849875960726864349256393890887164503466778762708787943173939101629934126134839206659708966162528049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P03AtanP4 * (q11EdgeS003G019082P03AtanDown ^ 2)) = N3.frac (10918714403849875960726864349256393890887164503466778762708787943173939101629934126134839206659708966162528049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10918714403849875960726864349256393890887164503466778762708787943173939101629934126134839206659708966162528049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10918714403849875960726864349256393890887164503466778762708787943173939101629934126134839206659708966162528049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P03AtanP4 * (q11EdgeS003G019082P03AtanDown ^ 2)) = q11EdgeS003G019082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P03AtanDown ^ 2) 4 q11EdgeS003G019082P03AtanP4 q11EdgeS003G019082P03AtanP5 q11EdgeS003G019082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_98833b98df6fa6ac : q11EdgeS003G019082P03AtanP6 = N3.frac (70114171692859616000993926992059174925336826216982806104168905610189502439876712340220250430954129675376366886458020963115011316641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G019082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P03AtanP6_exact : (q11EdgeS003G019082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G019082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G019082P03AtanP6 = N3.frac (70114171692859616000993926992059174925336826216982806104168905610189502439876712340220250430954129675376366886458020963115011316641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_98833b98df6fa6ac
  have hBridge2 : q11EdgeS003G019082P03AtanP5 = N3.frac (10918714403849875960726864349256393890887164503466778762708787943173939101629934126134839206659708966162528049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c45ee72052583732
  have hBridge3 : q11EdgeS003G019082P03AtanDown = N3.frac (-80134060697) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80134060697 : Int) * (-80134060697 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6421467683790480125809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P03AtanDown ^ 2) = (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanDown) := pow_two q11EdgeS003G019082P03AtanDown
  have hBridge10 : (q11EdgeS003G019082P03AtanDown ^ 2) = N3.frac (6421467683790480125809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10918714403849875960726864349256393890887164503466778762708787943173939101629934126134839206659708966162528049 : Int) * (6421467683790480125809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (70114171692859616000993926992059174925336826216982806104168905610189502439876712340220250430954129675376366886458020963115011316641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P03AtanP5 * (q11EdgeS003G019082P03AtanDown ^ 2)) = N3.frac (70114171692859616000993926992059174925336826216982806104168905610189502439876712340220250430954129675376366886458020963115011316641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70114171692859616000993926992059174925336826216982806104168905610189502439876712340220250430954129675376366886458020963115011316641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (70114171692859616000993926992059174925336826216982806104168905610189502439876712340220250430954129675376366886458020963115011316641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P03AtanP5 * (q11EdgeS003G019082P03AtanDown ^ 2)) = q11EdgeS003G019082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P03AtanDown ^ 2) 5 q11EdgeS003G019082P03AtanP5 q11EdgeS003G019082P03AtanP6 q11EdgeS003G019082P03AtanP5_exact hBridge19
def q11EdgeS003G019082P03AtanSeries : QI := ⟨((-11248496447541970938446732118556647170337737310213445325959507228057055451630587971670760641892506090459048509745527047873887907139852410221171553652548572309633 : Rat) / (45045 * 2 ^ 520)), ((-11248496447401312838562047470936511965466581817279035577639154182151944187391677836259011687615472016678609202357491889889999682349569694912662788747090231007103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G019082P03AtanShifted : QI := ⟨((2539467230391727905394826244577299474443468727305607197664622128925469503025173505482433408488025513383739438936495949656045486711757806980033849663062039866451906366743128399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2539467230405142107149769086891134477293287454267604335286716737136993174786217410924743908344324102198312727510870184657880407321891165988707605771813868777572072869159098033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G019082P03AtanPositive : QI := ⟨((20621905748055354822823199540974263979636145359664322222601065589535623979398484241683862039355563249288364098486982909752348808137840929418396166206801075365912846862986914127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20621905748068769024651867323254439837753336151573118962128959518229152577880665576964117712641386120765295837715767321133614574091237260126375017976107608042076605128034604721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G019082P03AtanValue : QI := ⟨((1537744565627 : Rat) / 1099511627776), ((1537744565629 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d45760aadffca26a : q11EdgeS003G019082P03AtanSeries.lo = N3.frac (-11248496447541970938446732118556647170337737310213445325959507228057055451630587971670760641892506090459048509745527047873887907139852410221171553652548572309633) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1d4555033669c4c : q11EdgeS003G019082P03AtanSeries.hi = N3.frac (-11248496447401312838562047470936511965466581817279035577639154182151944187391677836259011687615472016678609202357491889889999682349569694912662788747090231007103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P03AtanSeries_exact : atser q11EdgeS003G019082P03AtanRatio = q11EdgeS003G019082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G019082P03AtanRatio q11EdgeS003G019082P03AtanDown q11EdgeS003G019082P03AtanUp q11EdgeS003G019082P03AtanH0 q11EdgeS003G019082P03AtanP6 q11EdgeS003G019082P03AtanSeries
    q11EdgeS003G019082P03AtanDown_exact q11EdgeS003G019082P03AtanUp_exact q11EdgeS003G019082P03AtanH0_exact q11EdgeS003G019082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P03AtanDown = N3.frac (-80134060697) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G019082P03AtanUp = N3.frac (-10016757587) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G019082P03AtanH0 = N3.frac (8931703947924782043466816337875814004551839304772342012650366716726054882313817721373332046278310766584012924504144165525173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f21fe2089573875
  have hBridge7 : q11EdgeS003G019082P03AtanP6 = N3.frac (70114171692859616000993926992059174925336826216982806104168905610189502439876712340220250430954129675376366886458020963115011316641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_98833b98df6fa6ac
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-80134060697 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80134060696 rfl
  have hBridge11 : q11EdgeS003G019082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-80134060697 : Int) * (8931703947924782043466816337875814004551839304772342012650366716726054882313817721373332046278310766584012924504144165525173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-715733706290639011461665552724691739489039725131617136608567628317434287060688661086324824393601367924071891042047567188232628063425581 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanH0) = N3.frac (-715733706290639011461665552724691739489039725131617136608567628317434287060688661086324824393601367924071891042047567188232628063425581) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G019082P03AtanDown) = N3.frac (80134060697) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-80134060697) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (80134060697 : Int) * (70114171692859616000993926992059174925336826216982806104168905610189502439876712340220250430954129675376366886458020963115011316641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5618533290155491710123759757910056560482681675241041076556853186906989410189310059868018462382618635029418690398767959200756715039551780158777 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G019082P03AtanDown) * q11EdgeS003G019082P03AtanP6) = N3.frac (5618533290155491710123759757910056560482681675241041076556853186906989410189310059868018462382618635029418690398767959200756715039551780158777) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5618533290155491710123759757910056560482681675241041076556853186906989410189310059868018462382618635029418690398767959200756715039551780158777 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5618533290155491710123759757910056560482681675241041076556853186906989410189310059868018462382618635029418690398767959200756715039551780158777 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G019082P03AtanDown) * q11EdgeS003G019082P03AtanP6) / (13 : Rat)) = N3.frac (5618533290155491710123759757910056560482681675241041076556853186906989410189310059868018462382618635029418690398767959200756715039551780158777) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-715733706290639011461665552724691739489039725131617136608567628317434287060688661086324824393601367924071891042047567188232628063425581 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5618533290155491710123759757910056560482681675241041076556853186906989410189310059868018462382618635029418690398767959200756715039551780158777 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11248496447541970938446732118556647170337737310213445325959507228057055451630587971670760641892506090459048509745527047873887907139852410221171553652548572309633 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanH0) - (((-q11EdgeS003G019082P03AtanDown) * q11EdgeS003G019082P03AtanP6) / (13 : Rat))) = N3.frac (-11248496447541970938446732118556647170337737310213445325959507228057055451630587971670760641892506090459048509745527047873887907139852410221171553652548572309633) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-715733706290639011461665552724691739489039725131617136608567628317434287060688661086324824393601367924071891042047567188232628063425581 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5618533290155491710123759757910056560482681675241041076556853186906989410189310059868018462382618635029418690398767959200756715039551780158777 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11248496447541932002011031340999096012682614993521481180975497807642394912638002706234148029973791205091104198198386294002363443677895148977136329558712071985023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanH0) + (((-q11EdgeS003G019082P03AtanDown) * q11EdgeS003G019082P03AtanP6) / (13 : Rat))) = N3.frac (-11248496447541932002011031340999096012682614993521481180975497807642394912638002706234148029973791205091104198198386294002363443677895148977136329558712071985023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-10016757587 : Int) * 1099511627776 - (-80134060697 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G019082P03AtanUp - q11EdgeS003G019082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-11248496447541932002011031340999096012682614993521481180975497807642394912638002706234148029973791205091104198198386294002363443677895148977136329558712071985023 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11248496447401312838562047470936511965466581817279035577639154182151944187391677836259011687615472016678609202357491889889999682349569694912662788747090231007103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanH0) + (((-q11EdgeS003G019082P03AtanDown) * q11EdgeS003G019082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G019082P03AtanUp - q11EdgeS003G019082P03AtanDown)) = N3.frac (-11248496447401312838562047470936511965466581817279035577639154182151944187391677836259011687615472016678609202357491889889999682349569694912662788747090231007103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G019082P03AtanSeries.lo = N3.frac (-11248496447541970938446732118556647170337737310213445325959507228057055451630587971670760641892506090459048509745527047873887907139852410221171553652548572309633) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d45760aadffca26a
  have hBridge53 : q11EdgeS003G019082P03AtanSeries.hi = N3.frac (-11248496447401312838562047470936511965466581817279035577639154182151944187391677836259011687615472016678609202357491889889999682349569694912662788747090231007103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1d4555033669c4c
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-11248496447541970938446732118556647170337737310213445325959507228057055451630587971670760641892506090459048509745527047873887907139852410221171553652548572309633 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11248496447541970938446732118556647170337737310213445325959507228057055451630587971670760641892506090459048509745527047873887907139852410221171553652548572309633 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanH0) - (((-q11EdgeS003G019082P03AtanDown) * q11EdgeS003G019082P03AtanP6) / (13 : Rat))) = q11EdgeS003G019082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-11248496447401312838562047470936511965466581817279035577639154182151944187391677836259011687615472016678609202357491889889999682349569694912662788747090231007103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11248496447401312838562047470936511965466581817279035577639154182151944187391677836259011687615472016678609202357491889889999682349569694912662788747090231007103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G019082P03AtanDown * q11EdgeS003G019082P03AtanH0) + (((-q11EdgeS003G019082P03AtanDown) * q11EdgeS003G019082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G019082P03AtanUp - q11EdgeS003G019082P03AtanDown)) = q11EdgeS003G019082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ed4e400d91411ab0 : q11EdgeS003G019082P03AtanShifted.lo = N3.frac (2539467230391727905394826244577299474443468727305607197664622128925469503025173505482433408488025513383739438936495949656045486711757806980033849663062039866451906366743128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1479eb85e279ded3 : q11EdgeS003G019082P03AtanShifted.hi = N3.frac (2539467230405142107149769086891134477293287454267604335286716737136993174786217410924743908344324102198312727510870184657880407321891165988707605771813868777572072869159098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P03AtanShifted_exact : atanS q11EdgeS003G019082P03AtanReduced = q11EdgeS003G019082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G019082P03AtanReduced q11EdgeS003G019082P03AtanRatio q11EdgeS003G019082P03AtanIndex q11EdgeS003G019082P03AtanSeries q11EdgeS003G019082P03AtanShifted
    q11EdgeS003G019082P03AtanIndex_exact q11EdgeS003G019082P03AtanRatio_exact q11EdgeS003G019082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G019082P03AtanSeries.lo = N3.frac (-11248496447541970938446732118556647170337737310213445325959507228057055451630587971670760641892506090459048509745527047873887907139852410221171553652548572309633) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d45760aadffca26a
  have hBridge9 : q11EdgeS003G019082P03AtanSeries.hi = N3.frac (-11248496447401312838562047470936511965466581817279035577639154182151944187391677836259011687615472016678609202357491889889999682349569694912662788747090231007103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1d4555033669c4c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11248496447541970938446732118556647170337737310213445325959507228057055451630587971670760641892506090459048509745527047873887907139852410221171553652548572309633 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2539467230391727905394826244577299474443468727305607197664622128925469503025173505482433408488025513383739438936495949656045486711757806980033849663062039866451906366743128399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G019082P03AtanSeries.lo) = N3.frac (2539467230391727905394826244577299474443468727305607197664622128925469503025173505482433408488025513383739438936495949656045486711757806980033849663062039866451906366743128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11248496447401312838562047470936511965466581817279035577639154182151944187391677836259011687615472016678609202357491889889999682349569694912662788747090231007103 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2539467230405142107149769086891134477293287454267604335286716737136993174786217410924743908344324102198312727510870184657880407321891165988707605771813868777572072869159098033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G019082P03AtanSeries.hi) = N3.frac (2539467230405142107149769086891134477293287454267604335286716737136993174786217410924743908344324102198312727510870184657880407321891165988707605771813868777572072869159098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G019082P03AtanShifted.lo = N3.frac (2539467230391727905394826244577299474443468727305607197664622128925469503025173505482433408488025513383739438936495949656045486711757806980033849663062039866451906366743128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed4e400d91411ab0
  have hBridge21 : q11EdgeS003G019082P03AtanShifted.hi = N3.frac (2539467230405142107149769086891134477293287454267604335286716737136993174786217410924743908344324102198312727510870184657880407321891165988707605771813868777572072869159098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1479eb85e279ded3
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2539467230391727905394826244577299474443468727305607197664622128925469503025173505482433408488025513383739438936495949656045486711757806980033849663062039866451906366743128399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2539467230391727905394826244577299474443468727305607197664622128925469503025173505482433408488025513383739438936495949656045486711757806980033849663062039866451906366743128399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G019082P03AtanSeries.lo) = q11EdgeS003G019082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2539467230405142107149769086891134477293287454267604335286716737136993174786217410924743908344324102198312727510870184657880407321891165988707605771813868777572072869159098033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2539467230405142107149769086891134477293287454267604335286716737136993174786217410924743908344324102198312727510870184657880407321891165988707605771813868777572072869159098033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G019082P03AtanSeries.hi) = q11EdgeS003G019082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G019082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_424965078ff51130 : q11EdgeS003G019082P03AtanPositive.lo = N3.frac (20621905748055354822823199540974263979636145359664322222601065589535623979398484241683862039355563249288364098486982909752348808137840929418396166206801075365912846862986914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f0a13625c0a8c95 : q11EdgeS003G019082P03AtanPositive.hi = N3.frac (20621905748068769024651867323254439837753336151573118962128959518229152577880665576964117712641386120765295837715767321133614574091237260126375017976107608042076605128034604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P03AtanPositive_exact : atanP q11EdgeS003G019082P03AtanMagnitude = q11EdgeS003G019082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G019082P03AtanMagnitude q11EdgeS003G019082P03AtanReduced q11EdgeS003G019082P03AtanShifted q11EdgeS003G019082P03AtanPositive
    q11EdgeS003G019082P03AtanReduced_exact q11EdgeS003G019082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P03AtanMagnitude = N3.frac (184107043907985572213) (32025250681250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32025250681250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32025250681249999999 rfl
  have hInt7 : (1 : Int) * 32025250681250000000 < (184107043907985572213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152081793226735572212 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G019082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G019082P03AtanShifted.lo = N3.frac (2539467230391727905394826244577299474443468727305607197664622128925469503025173505482433408488025513383739438936495949656045486711757806980033849663062039866451906366743128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed4e400d91411ab0
  have hBridge24 : q11EdgeS003G019082P03AtanShifted.hi = N3.frac (2539467230405142107149769086891134477293287454267604335286716737136993174786217410924743908344324102198312727510870184657880407321891165988707605771813868777572072869159098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1479eb85e279ded3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2539467230405142107149769086891134477293287454267604335286716737136993174786217410924743908344324102198312727510870184657880407321891165988707605771813868777572072869159098033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20621905748055354822823199540974263979636145359664322222601065589535623979398484241683862039355563249288364098486982909752348808137840929418396166206801075365912846862986914127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082P03AtanShifted.hi) = N3.frac (20621905748055354822823199540974263979636145359664322222601065589535623979398484241683862039355563249288364098486982909752348808137840929418396166206801075365912846862986914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2539467230391727905394826244577299474443468727305607197664622128925469503025173505482433408488025513383739438936495949656045486711757806980033849663062039866451906366743128399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20621905748068769024651867323254439837753336151573118962128959518229152577880665576964117712641386120765295837715767321133614574091237260126375017976107608042076605128034604721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082P03AtanShifted.lo) = N3.frac (20621905748068769024651867323254439837753336151573118962128959518229152577880665576964117712641386120765295837715767321133614574091237260126375017976107608042076605128034604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G019082P03AtanPositive.lo = N3.frac (20621905748055354822823199540974263979636145359664322222601065589535623979398484241683862039355563249288364098486982909752348808137840929418396166206801075365912846862986914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_424965078ff51130
  have hBridge46 : q11EdgeS003G019082P03AtanPositive.hi = N3.frac (20621905748068769024651867323254439837753336151573118962128959518229152577880665576964117712641386120765295837715767321133614574091237260126375017976107608042076605128034604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f0a13625c0a8c95
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20621905748055354822823199540974263979636145359664322222601065589535623979398484241683862039355563249288364098486982909752348808137840929418396166206801075365912846862986914127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20621905748055354822823199540974263979636145359664322222601065589535623979398484241683862039355563249288364098486982909752348808137840929418396166206801075365912846862986914127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082P03AtanShifted.hi) = q11EdgeS003G019082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20621905748068769024651867323254439837753336151573118962128959518229152577880665576964117712641386120765295837715767321133614574091237260126375017976107608042076605128034604721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20621905748068769024651867323254439837753336151573118962128959518229152577880665576964117712641386120765295837715767321133614574091237260126375017976107608042076605128034604721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082P03AtanShifted.lo) = q11EdgeS003G019082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G019082P03AtanValue_exact : atanI q11EdgeS003G019082P03AtanArgument = q11EdgeS003G019082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G019082P03AtanArgument q11EdgeS003G019082P03AtanMagnitude q11EdgeS003G019082P03AtanPositive q11EdgeS003G019082P03AtanValue
    q11EdgeS003G019082P03AtanMagnitude_exact q11EdgeS003G019082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P03AtanArgument = N3.frac (184107043907985572213) (32025250681250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32025250681250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32025250681249999999 rfl
  have hInt7 : (0 : Int) * 32025250681250000000 ≤ (184107043907985572213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 184107043907985572213 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G019082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082P03AtanPositive.lo = N3.frac (20621905748055354822823199540974263979636145359664322222601065589535623979398484241683862039355563249288364098486982909752348808137840929418396166206801075365912846862986914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_424965078ff51130
  have hBridge10 : q11EdgeS003G019082P03AtanPositive.hi = N3.frac (20621905748068769024651867323254439837753336151573118962128959518229152577880665576964117712641386120765295837715767321133614574091237260126375017976107608042076605128034604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f0a13625c0a8c95
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1537744565627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20621905748055354822823199540974263979636145359664322222601065589535623979398484241683862039355563249288364098486982909752348808137840929418396166206801075365912846862986914127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4100031045842011670991657883282411244181837749979361918017050003286109945475581094312208571104721571314532532676266217495879877253597315671486216067800694472957197164899991552 rfl
  have hInt13 : (20621905748055354822823199540974263979636145359664322222601065589535623979398484241683862039355563249288364098486982909752348808137840929418396166206801075365912846862986914127 : Int) * 1099511627776 < ((1537744565627 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10644956947426159382482755106077509136978026346421623426210435964302924740429275438159481559777313704571636535976328122365139254857343437337232136458543497527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G019082P03AtanPositive.lo) = N3.frac (1537744565627) 1099511627776 := root129_rdn_cert (1537744565627 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1537744565629 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20621905748068769024651867323254439837753336151573118962128959518229152577880665576964117712641386120765295837715767321133614574091237260126375017976107608042076605128034604721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4104113940528149773921371547892561043021566865414511868678866390048198144769857049794462361434344128907866495613214752317100877538098382516411241020803827613317128443444330495 rfl
  have hInt17 : (20621905748068769024651867323254439837753336151573118962128959518229152577880665576964117712641386120765295837715767321133614574091237260126375017976107608042076605128034604721 : Int) * 1099511627776 ≤ (1537744565629 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10640874052740021279553041441467359338138297230986473475548619577540836541134999482677227769447691146978302573039379587543918254572842370492307111505540364386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G019082P03AtanPositive.hi) = N3.frac (1537744565629) 1099511627776 := root129_rup_cert (1537744565629 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G019082P03AtanValue.lo = N3.frac (1537744565627) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G019082P03AtanValue.hi = N3.frac (1537744565629) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1537744565627 : Int) * 1099511627776 = (1537744565627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G019082P03AtanPositive.lo) = q11EdgeS003G019082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1537744565629 : Int) * 1099511627776 = (1537744565629 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G019082P03AtanPositive.hi) = q11EdgeS003G019082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G019082P03 : EV := ⟨⟨((-181492294777 : Rat) / 549755813888), ((-362984589543 : Rat) / 1099511627776)⟩, ⟨((311473073263 : Rat) / 549755813888), ((1245892293063 : Rat) / 2199023255552)⟩, ⟨((1537744565627 : Rat) / 1099511627776), ((1537744565629 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G019082P03AtU_exact : edge q11EdgeS003G019082P03U q11EdgeS003G019082Y = q11EdgeS003G019082P03 := by
  refine q11Edge082_exact q11EdgeS003G019082P03U q11EdgeS003G019082Y q11EdgeS003G019082P03LogArgument q11EdgeS003G019082P03AtanArgument q11EdgeS003G019082P03LogValue q11EdgeS003G019082P03AtanValue q11EdgeS003G019082P03
    q11EdgeS003G019082P03LogArgument_exact q11EdgeS003G019082P03AtanArgument_exact q11EdgeS003G019082P03LogValue_exact q11EdgeS003G019082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P03U = N3.frac (552321131723956716639) (318132570015535711250) := rfl
  have hBridge5 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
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
  have hInt17 : 0 < (318132570015535711250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318132570015535711249 rfl
  have hInt18 : (0 : Int) * 318132570015535711250 ≤ (552321131723956716639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 552321131723956716639 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G019082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254506056012428569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254506056012428568 rfl
  have hInt22 : (0 : Int) * 254506056012428569 ≤ (76860601635000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76860601635000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G019082P03LogValue.lo = N3.frac (311473073263) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G019082P03LogValue.hi = N3.frac (1245892293063) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (311473073263 : Int) * (549755813888 : Int) = (311473073263 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P03LogValue.lo) = N3.frac (311473073263) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1245892293063 : Int) * (2199023255552 : Int) = (1245892293063 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P03LogValue.hi) = N3.frac (1245892293063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G019082P03AtanValue.lo = N3.frac (1537744565627) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G019082P03AtanValue.hi = N3.frac (1537744565629) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((311473073263 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-238282740625 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P03LogValue.lo) - (1 : Rat)) = N3.frac (-238282740625) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (318132570015535711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (279832367925075167588116332544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (552321131723956716639 : Int) * (-238282740625 : Int) * (279832367925075167588116332544 : Int) = (-210573748755657659855387934015 : Int) * 318132570015535711250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P03LogValue.lo) - (1 : Rat))) = N3.frac (-210573748755657659855387934015) (279832367925075167588116332544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76860601635000000 : Int) * (1537744565627 : Int) * (4372380748829299493564317696 : Int) = (1846749569922546265627265625 : Int) * 254506056012428569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G019082Y * q11EdgeS003G019082P03AtanValue.lo) = N3.frac (1846749569922546265627265625) (4372380748829299493564317696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (279832367925075167588116332544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (279832367925075167588116332544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-210573748755657659855387934015 : Int) * 4372380748829299493564317696 + (1846749569922546265627265625 : Int) * 279832367925075167588116332544) * (279832367925075167588116332544 : Int) = (-92381776280614698855242934015 : Int) * 279832367925075167588116332544 * 4372380748829299493564317696 := rfl
  have hBridge57 : ((q11EdgeS003G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P03AtanValue.lo)) = N3.frac (-92381776280614698855242934015) (279832367925075167588116332544) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1245892293063 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-953130962489 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P03LogValue.hi) - (1 : Rat)) = N3.frac (-953130962489) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (318132570015535711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (699580919812687918970290831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (552321131723956716639 : Int) * (-953130962489 : Int) * (699580919812687918970290831360000 : Int) = (-526434371883068617189506311154471 : Int) * 318132570015535711250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P03LogValue.hi) - (1 : Rat))) = N3.frac (-526434371883068617189506311154471) (699580919812687918970290831360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (76860601635000000 : Int) * (1537744565629 : Int) * (4372380748829299493564317696 : Int) = (1846749569924948159428359375 : Int) * 254506056012428569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G019082Y * q11EdgeS003G019082P03AtanValue.hi) = N3.frac (1846749569924948159428359375) (4372380748829299493564317696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (699580919812687918970290831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (699580919812687918970290831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-526434371883068617189506311154471 : Int) * 4372380748829299493564317696 + (1846749569924948159428359375 : Int) * 699580919812687918970290831360000) * (699580919812687918970290831360000 : Int) = (-230954440695076911680968811154471 : Int) * 699580919812687918970290831360000 * 4372380748829299493564317696 := rfl
  have hBridge77 : ((q11EdgeS003G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P03AtanValue.hi)) = N3.frac (-230954440695076911680968811154471) (699580919812687918970290831360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (279832367925075167588116332544 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-362984589554 : Int) * 279832367925075167588116332544 ≤ (-92381776280614698855242934015 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70389839369968925732803444736 rfl
  have hInt80 : (-92381776280614698855242934015 : Int) * 1099511627776 < ((-362984589554 : Int)+1) * 279832367925075167588116332544 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209442528555106241855312887807 rfl
  have hBridge81 : (rdn ((q11EdgeS003G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P03AtanValue.lo))) = N3.frac (-362984589554) 1099511627776 := root129_rdn_cert (-362984589554 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (699580919812687918970290831360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-362984589543 : Int)-1) * 699580919812687918970290831360000 < (-230954440695076911680968811154471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282829598941542598376168309653503 rfl
  have hInt84 : (-230954440695076911680968811154471 : Int) * 1099511627776 ≤ (-362984589543 : Int) * 699580919812687918970290831360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 416751320871145320594122521706496 rfl
  have hBridge85 : (rup ((q11EdgeS003G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P03AtanValue.hi))) = N3.frac (-362984589543) 1099511627776 := root129_rup_cert (-362984589543 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G019082P03.g.lo = N3.frac (-181492294777) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-362984589554 : Int) * 549755813888 = (-181492294777 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P03AtanValue.lo))) = q11EdgeS003G019082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G019082P03.g.hi = N3.frac (-362984589543) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-362984589543 : Int) * 1099511627776 = (-362984589543 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P03AtanValue.hi))) = q11EdgeS003G019082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G019082P03.l.lo = N3.frac (311473073263) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (311473073263 : Int) * 549755813888 = (311473073263 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P03LogValue.lo) = q11EdgeS003G019082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G019082P03.l.hi = N3.frac (1245892293063) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1245892293063 : Int) * 2199023255552 = (1245892293063 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P03LogValue.hi) = q11EdgeS003G019082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G019082P03.a.lo = N3.frac (1537744565627) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1537744565627 : Int) * 1099511627776 = (1537744565627 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G019082P03AtanValue.lo = q11EdgeS003G019082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G019082P03.a.hi = N3.frac (1537744565629) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1537744565629 : Int) * 1099511627776 = (1537744565629 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G019082P03AtanValue.hi = q11EdgeS003G019082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G019082P03_exact : edge (q11EdgeS003G019082X - pinnedEdge 3) q11EdgeS003G019082Y = q11EdgeS003G019082P03 := by
  rw [q11EdgeS003G019082P03U_exact]
  exact q11EdgeS003G019082P03AtU_exact

end Li2Lean.P0.Q11Data
end
