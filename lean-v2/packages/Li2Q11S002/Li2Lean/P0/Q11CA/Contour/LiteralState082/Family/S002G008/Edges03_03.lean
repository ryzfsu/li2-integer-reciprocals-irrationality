/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G008.Coordinates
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
def q11EdgeS002G008082P03U : Rat := ((2222271571795102597119 : Rat) / 1255777126167308311250)
def q11EdgeS002G008082P03LogArgument : Rat := ((4976360722976152730626484797843378827100161 : Rat) / 1576976190605023776542869006013326876562500)
def q11EdgeS002G008082P03AtanArgument : Rat := ((740757190598367532373 : Rat) / 64867201237500000000)
theorem q11EdgeS002G008082P03U_exact : q11EdgeS002G008082X - pinnedEdge 3 = q11EdgeS002G008082P03U := by
  have hBridge1 : q11EdgeS002G008082X = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255777126167308311250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12028529102598681166601 : Int) * 32 - (20 : Int) * 5023108504669233245000) * (1255777126167308311250 : Int) = (2222271571795102597119 : Int) * 5023108504669233245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G008082X - pinnedEdge 3) = N3.frac (2222271571795102597119) (1255777126167308311250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G008082P03U = N3.frac (2222271571795102597119) (1255777126167308311250) := rfl
  have hInt9 : (1255777126167308311250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255777126167308311250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2222271571795102597119 : Int) * 1255777126167308311250 = (2222271571795102597119 : Int) * 1255777126167308311250 := rfl
  have hBridge12 : (q11EdgeS002G008082X - pinnedEdge 3) = q11EdgeS002G008082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G008082P03LogArgument_exact : q11EdgeS002G008082P03U ^ 2 + q11EdgeS002G008082Y ^ 2 = q11EdgeS002G008082P03LogArgument := by
  have hBridge1 : q11EdgeS002G008082P03U = N3.frac (2222271571795102597119) (1255777126167308311250) := rfl
  have hInt2 : (1255777126167308311250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255777126167308311250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576976190605023776542869006013326876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222271571795102597119 : Int) * (2222271571795102597119 : Int) * (1576976190605023776542869006013326876562500 : Int) = (4938490938808675836843828547843378827100161 : Int) * 1255777126167308311250 * 1255777126167308311250 := rfl
  have hBridge6 : (q11EdgeS002G008082P03U * q11EdgeS002G008082P03U) = N3.frac (4938490938808675836843828547843378827100161) (1576976190605023776542869006013326876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P03U ^ 2) = (q11EdgeS002G008082P03U * q11EdgeS002G008082P03U) := pow_two q11EdgeS002G008082P03U
  have hBridge8 : (q11EdgeS002G008082P03U ^ 2) = N3.frac (4938490938808675836843828547843378827100161) (1576976190605023776542869006013326876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt10 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155681282970000000 : Int) * (155681282970000000 : Int) * (1009264761987215216987436163848529201 : Int) = (24236661867185212020900000000000000 : Int) * 1004621700933846649 * 1004621700933846649 := rfl
  have hBridge14 : (q11EdgeS002G008082Y * q11EdgeS002G008082Y) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G008082Y ^ 2) = (q11EdgeS002G008082Y * q11EdgeS002G008082Y) := pow_two q11EdgeS002G008082Y
  have hBridge16 : (q11EdgeS002G008082Y ^ 2) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := hBridge15.trans hBridge14
  have hInt17 : (1576976190605023776542869006013326876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1576976190605023776542869006013326876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4938490938808675836843828547843378827100161 : Int) * 1009264761987215216987436163848529201 + (24236661867185212020900000000000000 : Int) * 1576976190605023776542869006013326876562500) * (1576976190605023776542869006013326876562500 : Int) = (4976360722976152730626484797843378827100161 : Int) * 1576976190605023776542869006013326876562500 * 1009264761987215216987436163848529201 := rfl
  have hBridge21 : ((q11EdgeS002G008082P03U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = N3.frac (4976360722976152730626484797843378827100161) (1576976190605023776542869006013326876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G008082P03LogArgument = N3.frac (4976360722976152730626484797843378827100161) (1576976190605023776542869006013326876562500) := rfl
  have hInt23 : (1576976190605023776542869006013326876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576976190605023776542869006013326876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4976360722976152730626484797843378827100161 : Int) * 1576976190605023776542869006013326876562500 = (4976360722976152730626484797843378827100161 : Int) * 1576976190605023776542869006013326876562500 := rfl
  have hBridge26 : ((q11EdgeS002G008082P03U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = q11EdgeS002G008082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G008082P03AtanArgument_exact : q11EdgeS002G008082P03U / q11EdgeS002G008082Y = q11EdgeS002G008082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G008082P03U = N3.frac (2222271571795102597119) (1255777126167308311250) := rfl
  have hBridge2 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt3 : (1255777126167308311250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64867201237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (155681282970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2222271571795102597119 : Int) * 1004621700933846649 * (64867201237500000000 : Int) = (740757190598367532373 : Int) * 1255777126167308311250 * (155681282970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G008082P03U / q11EdgeS002G008082Y) = N3.frac (740757190598367532373) (64867201237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G008082P03AtanArgument = N3.frac (740757190598367532373) (64867201237500000000) := rfl
  have hInt10 : (64867201237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (64867201237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (740757190598367532373 : Int) * 64867201237500000000 = (740757190598367532373 : Int) * 64867201237500000000 := rfl
  have hBridge13 : (q11EdgeS002G008082P03U / q11EdgeS002G008082Y) = q11EdgeS002G008082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G008082P03LogK : Int := 2
def q11EdgeS002G008082P03LogDown : Rat := ((108426781257 : Rat) / 137438953472)
def q11EdgeS002G008082P03LogUp : Rat := ((867414250057 : Rat) / 1099511627776)
def q11EdgeS002G008082P03LogY : Rat := ((-29012172215 : Rat) / 245865734729)
theorem q11EdgeS002G008082P03LogK_exact : logRed q11EdgeS002G008082P03LogArgument = q11EdgeS002G008082P03LogK := by
  have hBridge1 : q11EdgeS002G008082P03LogArgument = N3.frac (4976360722976152730626484797843378827100161) (1576976190605023776542869006013326876562500) := rfl
  have hInt2 : (1576976190605023776542869006013326876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (418557548119041891929883965083954103651941 : Int) * 4976360722976152730626484797843378827100161 + (-1320814705493858371800731428517625040414217 : Int) * 1576976190605023776542869006013326876562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G008082P03LogArgument.num = (4976360722976152730626484797843378827100161 : Int) ∧ q11EdgeS002G008082P03LogArgument.den = (1576976190605023776542869006013326876562500 : Nat) := N3.canonical hInt2 (418557548119041891929883965083954103651941) (-1320814705493858371800731428517625040414217) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4976360722976152730626484797843378827100161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4976360722976152730626484797843378827100161 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4976360722976152730626484797843378827100161 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576976190605023776542869006013326876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576976190605023776542869006013326876562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576976190605023776542869006013326876562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576976190605023776542869006013326876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3153952381210047553085738012026653753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4976360722976152730626484797843378827100161 : Int) * 1 * (3153952381210047553085738012026653753125000 : Int) = (4976360722976152730626484797843378827100161 : Int) * 1576976190605023776542869006013326876562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G008082P03LogArgument / pow2z (1 : Int)) = N3.frac (4976360722976152730626484797843378827100161) (3153952381210047553085738012026653753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3153952381210047553085738012026653753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3153952381210047553085738012026653753124999 rfl
  have hInt41 : (4 : Int) * 3153952381210047553085738012026653753125000 < (4976360722976152730626484797843378827100161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2313272644088267979536502345423521468800482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G008082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G008082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G008082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4976360722976152730626484797843378827100161 : Int) - (Nat.log2 1576976190605023776542869006013326876562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G008082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G008082P03LogDown_exact : rdn (q11EdgeS002G008082P03LogArgument / pow2z q11EdgeS002G008082P03LogK) = q11EdgeS002G008082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G008082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G008082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P03LogArgument = N3.frac (4976360722976152730626484797843378827100161) (1576976190605023776542869006013326876562500) := rfl
  have hInt10 : (1576976190605023776542869006013326876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4976360722976152730626484797843378827100161 : Int) * 1 * (6307904762420095106171476024053307506250000 : Int) = (4976360722976152730626484797843378827100161 : Int) * 1576976190605023776542869006013326876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P03LogArgument / pow2z q11EdgeS002G008082P03LogK) = N3.frac (4976360722976152730626484797843378827100161) (6307904762420095106171476024053307506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6307904762420095106171476024053307506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (867414250056 : Int) * 6307904762420095106171476024053307506250000 ≤ (4976360722976152730626484797843378827100161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764243937186975590907400588512400051671936 rfl
  have hInt18 : (4976360722976152730626484797843378827100161 : Int) * 1099511627776 < ((867414250056 : Int)+1) * 6307904762420095106171476024053307506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5543660825233119515264075435540907454578063 rfl
  have hBridge19 : (rdn (q11EdgeS002G008082P03LogArgument / pow2z q11EdgeS002G008082P03LogK)) = N3.frac (867414250056) 1099511627776 := root129_rdn_cert (867414250056 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082P03LogDown = N3.frac (108426781257) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867414250056 : Int) * 137438953472 = (108426781257 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G008082P03LogArgument / pow2z q11EdgeS002G008082P03LogK)) = q11EdgeS002G008082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082P03LogUp_exact : rup (q11EdgeS002G008082P03LogArgument / pow2z q11EdgeS002G008082P03LogK) = q11EdgeS002G008082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G008082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G008082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P03LogArgument = N3.frac (4976360722976152730626484797843378827100161) (1576976190605023776542869006013326876562500) := rfl
  have hInt10 : (1576976190605023776542869006013326876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4976360722976152730626484797843378827100161 : Int) * 1 * (6307904762420095106171476024053307506250000 : Int) = (4976360722976152730626484797843378827100161 : Int) * 1576976190605023776542869006013326876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P03LogArgument / pow2z q11EdgeS002G008082P03LogK) = N3.frac (4976360722976152730626484797843378827100161) (6307904762420095106171476024053307506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6307904762420095106171476024053307506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((867414250057 : Int)-1) * 6307904762420095106171476024053307506250000 < (4976360722976152730626484797843378827100161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 764243937186975590907400588512400051671935 rfl
  have hInt18 : (4976360722976152730626484797843378827100161 : Int) * 1099511627776 ≤ (867414250057 : Int) * 6307904762420095106171476024053307506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5543660825233119515264075435540907454578064 rfl
  have hBridge19 : (rup (q11EdgeS002G008082P03LogArgument / pow2z q11EdgeS002G008082P03LogK)) = N3.frac (867414250057) 1099511627776 := root129_rup_cert (867414250057 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082P03LogUp = N3.frac (867414250057) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867414250057 : Int) * 1099511627776 = (867414250057 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G008082P03LogArgument / pow2z q11EdgeS002G008082P03LogK)) = q11EdgeS002G008082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082P03LogY_exact : logCoordinate q11EdgeS002G008082P03LogDown = q11EdgeS002G008082P03LogY := by
  have hBridge1 : q11EdgeS002G008082P03LogDown = N3.frac (108426781257) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((108426781257 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-29012172215 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G008082P03LogDown - (1 : Rat)) = N3.frac (-29012172215) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((108426781257 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (245865734729 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G008082P03LogDown + (1 : Rat)) = N3.frac (245865734729) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-29012172215 : Int) * 137438953472 * (245865734729 : Int) = (-29012172215 : Int) * 137438953472 * (245865734729 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G008082P03LogDown - (1 : Rat)) / (q11EdgeS002G008082P03LogDown + (1 : Rat))) = N3.frac (-29012172215) (245865734729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G008082P03LogDown = ((q11EdgeS002G008082P03LogDown - (1 : Rat)) / (q11EdgeS002G008082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G008082P03LogDown = N3.frac (-29012172215) (245865734729) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G008082P03LogY = N3.frac (-29012172215) (245865734729) := rfl
  have hInt23 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-29012172215 : Int) * 245865734729 = (-29012172215 : Int) * 245865734729 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G008082P03LogDown = q11EdgeS002G008082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G008082P03LogH0 : Rat := ((562006425514379388279123888546914155248923830015112390520995057810095680125646998052345449910724278973818184415038268 : Rat) / 559388206879575142363875643841801477753751923654255895529654557558733189857016893974724308531825910756220914990988293)
def q11EdgeS002G008082P03LogH1 : Rat := ((3110608941593597419947199852177846592228129790239261505301374350277140292268665820529399695751 : Rat) / 9253739975650218512820629300512402234178929344380972173689851223268761751855746221177426173173)
def q11EdgeS002G008082P03LogH2 : Rat := ((154620173106484060807109072473483164232258923904044794366963514631397728 : Rat) / 765404977114414424857246538662748587741071410517486349096735629841094265)
def q11EdgeS002G008082P03LogH3 : Rat := ((365728041322958678302166762469046558175266954319 : Rat) / 2532358940420097995509320211025089895845759653333)
def q11EdgeS002G008082P03LogH4 : Rat := ((672524909881836325793876 : Rat) / 5984545991869268673640659)
def q11EdgeS002G008082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082P03LogP1 : Rat := ((841706136632818006225 : Rat) / 60449959513830996703441)
def q11EdgeS002G008082P03LogP2 : Rat := ((708469220445344094022196022202584138750625 : Rat) / 3654197605223806631326580391089595809301240481)
def q11EdgeS002G008082P03LogP3 : Rat := ((596322890464314856123845968245912332309041564061979274972640625 : Rat) / 220896097291317294331095682153751396173469382544729105078422981195121)
def q11EdgeS002G008082P03LogP4 : Rat := ((501928636318433566045355119154385504326974235387952373159660183300832481735937890625 : Rat) / 13353160138023403337403505484144880568800763844705587552222007537184360392288234085393111361)
def q11EdgeS002G008082P03LogP5 : Rat := ((422476413340967461351000911571195894726844307053184799089395544127348794580197704728814317875744619140625 : Rat) / 807197989725216655647728201791921324319988345821437078686370212927464920428595806601333778545203334424561204893201)
def q11EdgeS002G008082P03LogP6 : Rat := ((355600989691715253963000337015809127218236615403280329110859551619276729585423823844757024733478262446009196546842285400390625 : Rat) / 48795085798535115697544289819022707115894491211073255470469227496012022615317203707417537536971194362402108292294349372940301989474204641)
theorem q11EdgeS002G008082P03LogH6_exact : hsum (q11EdgeS002G008082P03LogY ^ 2) 6 0 = q11EdgeS002G008082P03LogH6 := by
  have hBridge1 : q11EdgeS002G008082P03LogY = N3.frac (-29012172215) (245865734729) := rfl
  have hInt2 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29012172215 : Int) * (-29012172215 : Int) * (60449959513830996703441 : Int) = (841706136632818006225 : Int) * 245865734729 * 245865734729 := rfl
  have hBridge6 : (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) = N3.frac (841706136632818006225) (60449959513830996703441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P03LogY ^ 2) = (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) := pow_two q11EdgeS002G008082P03LogY
  have hBridge8 : (q11EdgeS002G008082P03LogY ^ 2) = N3.frac (841706136632818006225) (60449959513830996703441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G008082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G008082P03LogH5_exact : hsum (q11EdgeS002G008082P03LogY ^ 2) 5 1 = q11EdgeS002G008082P03LogH5 := by
  have hBridge1 : q11EdgeS002G008082P03LogY = N3.frac (-29012172215) (245865734729) := rfl
  have hInt2 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29012172215 : Int) * (-29012172215 : Int) * (60449959513830996703441 : Int) = (841706136632818006225 : Int) * 245865734729 * 245865734729 := rfl
  have hBridge6 : (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) = N3.frac (841706136632818006225) (60449959513830996703441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P03LogY ^ 2) = (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) := pow_two q11EdgeS002G008082P03LogY
  have hBridge8 : (q11EdgeS002G008082P03LogY ^ 2) = N3.frac (841706136632818006225) (60449959513830996703441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (841706136632818006225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 60449959513830996703441 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G008082P03LogY ^ 2) * q11EdgeS002G008082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082P03LogY ^ 2) * q11EdgeS002G008082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082P03LogY ^ 2) * q11EdgeS002G008082P03LogH6)) = q11EdgeS002G008082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P03LogY ^ 2) 5 0 q11EdgeS002G008082P03LogH6 q11EdgeS002G008082P03LogH5 q11EdgeS002G008082P03LogH6_exact hBridge32
theorem q11EdgeS002G008082P03LogH4_exact : hsum (q11EdgeS002G008082P03LogY ^ 2) 4 2 = q11EdgeS002G008082P03LogH4 := by
  have hBridge1 : q11EdgeS002G008082P03LogY = N3.frac (-29012172215) (245865734729) := rfl
  have hInt2 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29012172215 : Int) * (-29012172215 : Int) * (60449959513830996703441 : Int) = (841706136632818006225 : Int) * 245865734729 * 245865734729 := rfl
  have hBridge6 : (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) = N3.frac (841706136632818006225) (60449959513830996703441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P03LogY ^ 2) = (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) := pow_two q11EdgeS002G008082P03LogY
  have hBridge8 : (q11EdgeS002G008082P03LogY ^ 2) = N3.frac (841706136632818006225) (60449959513830996703441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P03LogH4 = N3.frac (672524909881836325793876) (5984545991869268673640659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (664949554652140963737851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (841706136632818006225 : Int) * (1 : Int) * (664949554652140963737851 : Int) = (841706136632818006225 : Int) * 60449959513830996703441 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G008082P03LogY ^ 2) * q11EdgeS002G008082P03LogH5) = N3.frac (841706136632818006225) (664949554652140963737851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (664949554652140963737851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5984545991869268673640659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 664949554652140963737851 + (841706136632818006225 : Int) * 9) * (5984545991869268673640659 : Int) = (672524909881836325793876 : Int) * 9 * 664949554652140963737851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082P03LogY ^ 2) * q11EdgeS002G008082P03LogH5)) = N3.frac (672524909881836325793876) (5984545991869268673640659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5984545991869268673640659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5984545991869268673640659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (672524909881836325793876 : Int) * 5984545991869268673640659 = (672524909881836325793876 : Int) * 5984545991869268673640659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082P03LogY ^ 2) * q11EdgeS002G008082P03LogH5)) = q11EdgeS002G008082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P03LogY ^ 2) 4 1 q11EdgeS002G008082P03LogH5 q11EdgeS002G008082P03LogH4 q11EdgeS002G008082P03LogH5_exact hBridge32
theorem q11EdgeS002G008082P03LogH3_exact : hsum (q11EdgeS002G008082P03LogY ^ 2) 3 3 = q11EdgeS002G008082P03LogH3 := by
  have hBridge1 : q11EdgeS002G008082P03LogY = N3.frac (-29012172215) (245865734729) := rfl
  have hInt2 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29012172215 : Int) * (-29012172215 : Int) * (60449959513830996703441 : Int) = (841706136632818006225 : Int) * 245865734729 * 245865734729 := rfl
  have hBridge6 : (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) = N3.frac (841706136632818006225) (60449959513830996703441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P03LogY ^ 2) = (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) := pow_two q11EdgeS002G008082P03LogY
  have hBridge8 : (q11EdgeS002G008082P03LogY ^ 2) = N3.frac (841706136632818006225) (60449959513830996703441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P03LogH3 = N3.frac (365728041322958678302166762469046558175266954319) (2532358940420097995509320211025089895845759653333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P03LogH4 = N3.frac (672524909881836325793876) (5984545991869268673640659) := rfl
  have hInt19 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5984545991869268673640659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (361765562917156856501331458717869985120822807619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (841706136632818006225 : Int) * (672524909881836325793876 : Int) * (361765562917156856501331458717869985120822807619 : Int) = (566068343685974542976471964453796150634878100 : Int) * 60449959513830996703441 * 5984545991869268673640659 := rfl
  have hBridge23 : ((q11EdgeS002G008082P03LogY ^ 2) * q11EdgeS002G008082P03LogH4) = N3.frac (566068343685974542976471964453796150634878100) (361765562917156856501331458717869985120822807619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (361765562917156856501331458717869985120822807619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2532358940420097995509320211025089895845759653333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 361765562917156856501331458717869985120822807619 + (566068343685974542976471964453796150634878100 : Int) * 7) * (2532358940420097995509320211025089895845759653333 : Int) = (365728041322958678302166762469046558175266954319 : Int) * 7 * 361765562917156856501331458717869985120822807619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082P03LogY ^ 2) * q11EdgeS002G008082P03LogH4)) = N3.frac (365728041322958678302166762469046558175266954319) (2532358940420097995509320211025089895845759653333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2532358940420097995509320211025089895845759653333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2532358940420097995509320211025089895845759653333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365728041322958678302166762469046558175266954319 : Int) * 2532358940420097995509320211025089895845759653333 = (365728041322958678302166762469046558175266954319 : Int) * 2532358940420097995509320211025089895845759653333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082P03LogY ^ 2) * q11EdgeS002G008082P03LogH4)) = q11EdgeS002G008082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P03LogY ^ 2) 3 2 q11EdgeS002G008082P03LogH4 q11EdgeS002G008082P03LogH3 q11EdgeS002G008082P03LogH4_exact hBridge32
theorem q11EdgeS002G008082P03LogH2_exact : hsum (q11EdgeS002G008082P03LogY ^ 2) 2 4 = q11EdgeS002G008082P03LogH2 := by
  have hBridge1 : q11EdgeS002G008082P03LogY = N3.frac (-29012172215) (245865734729) := rfl
  have hInt2 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29012172215 : Int) * (-29012172215 : Int) * (60449959513830996703441 : Int) = (841706136632818006225 : Int) * 245865734729 * 245865734729 := rfl
  have hBridge6 : (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) = N3.frac (841706136632818006225) (60449959513830996703441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P03LogY ^ 2) = (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) := pow_two q11EdgeS002G008082P03LogY
  have hBridge8 : (q11EdgeS002G008082P03LogY ^ 2) = N3.frac (841706136632818006225) (60449959513830996703441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P03LogH2 = N3.frac (154620173106484060807109072473483164232258923904044794366963514631397728) (765404977114414424857246538662748587741071410517486349096735629841094265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P03LogH3 = N3.frac (365728041322958678302166762469046558175266954319) (2532358940420097995509320211025089895845759653333) := rfl
  have hInt19 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2532358940420097995509320211025089895845759653333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153080995422882884971449307732549717548214282103497269819347125968218853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (841706136632818006225 : Int) * (365728041322958678302166762469046558175266954319 : Int) * (153080995422882884971449307732549717548214282103497269819347125968218853 : Int) = (307835536720235167131952948186689336808928360109504909523277732635775 : Int) * 60449959513830996703441 * 2532358940420097995509320211025089895845759653333 := rfl
  have hBridge23 : ((q11EdgeS002G008082P03LogY ^ 2) * q11EdgeS002G008082P03LogH3) = N3.frac (307835536720235167131952948186689336808928360109504909523277732635775) (153080995422882884971449307732549717548214282103497269819347125968218853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153080995422882884971449307732549717548214282103497269819347125968218853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (765404977114414424857246538662748587741071410517486349096735629841094265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 153080995422882884971449307732549717548214282103497269819347125968218853 + (307835536720235167131952948186689336808928360109504909523277732635775 : Int) * 5) * (765404977114414424857246538662748587741071410517486349096735629841094265 : Int) = (154620173106484060807109072473483164232258923904044794366963514631397728 : Int) * 5 * 153080995422882884971449307732549717548214282103497269819347125968218853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082P03LogY ^ 2) * q11EdgeS002G008082P03LogH3)) = N3.frac (154620173106484060807109072473483164232258923904044794366963514631397728) (765404977114414424857246538662748587741071410517486349096735629841094265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (765404977114414424857246538662748587741071410517486349096735629841094265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (765404977114414424857246538662748587741071410517486349096735629841094265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154620173106484060807109072473483164232258923904044794366963514631397728 : Int) * 765404977114414424857246538662748587741071410517486349096735629841094265 = (154620173106484060807109072473483164232258923904044794366963514631397728 : Int) * 765404977114414424857246538662748587741071410517486349096735629841094265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082P03LogY ^ 2) * q11EdgeS002G008082P03LogH3)) = q11EdgeS002G008082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P03LogY ^ 2) 2 3 q11EdgeS002G008082P03LogH3 q11EdgeS002G008082P03LogH2 q11EdgeS002G008082P03LogH3_exact hBridge32
theorem q11EdgeS002G008082P03LogH1_exact : hsum (q11EdgeS002G008082P03LogY ^ 2) 1 5 = q11EdgeS002G008082P03LogH1 := by
  have hBridge1 : q11EdgeS002G008082P03LogY = N3.frac (-29012172215) (245865734729) := rfl
  have hInt2 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29012172215 : Int) * (-29012172215 : Int) * (60449959513830996703441 : Int) = (841706136632818006225 : Int) * 245865734729 * 245865734729 := rfl
  have hBridge6 : (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) = N3.frac (841706136632818006225) (60449959513830996703441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P03LogY ^ 2) = (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) := pow_two q11EdgeS002G008082P03LogY
  have hBridge8 : (q11EdgeS002G008082P03LogY ^ 2) = N3.frac (841706136632818006225) (60449959513830996703441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P03LogH1 = N3.frac (3110608941593597419947199852177846592228129790239261505301374350277140292268665820529399695751) (9253739975650218512820629300512402234178929344380972173689851223268761751855746221177426173173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P03LogH2 = N3.frac (154620173106484060807109072473483164232258923904044794366963514631397728) (765404977114414424857246538662748587741071410517486349096735629841094265) := rfl
  have hInt19 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (765404977114414424857246538662748587741071410517486349096735629841094265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9253739975650218512820629300512402234178929344380972173689851223268761751855746221177426173173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (841706136632818006225 : Int) * (154620173106484060807109072473483164232258923904044794366963514631397728 : Int) * (9253739975650218512820629300512402234178929344380972173689851223268761751855746221177426173173 : Int) = (26028949710191249006990085340379180835153342112270780738090609187553041650083746803590971360 : Int) * 60449959513830996703441 * 765404977114414424857246538662748587741071410517486349096735629841094265 := rfl
  have hBridge23 : ((q11EdgeS002G008082P03LogY ^ 2) * q11EdgeS002G008082P03LogH2) = N3.frac (26028949710191249006990085340379180835153342112270780738090609187553041650083746803590971360) (9253739975650218512820629300512402234178929344380972173689851223268761751855746221177426173173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9253739975650218512820629300512402234178929344380972173689851223268761751855746221177426173173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9253739975650218512820629300512402234178929344380972173689851223268761751855746221177426173173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9253739975650218512820629300512402234178929344380972173689851223268761751855746221177426173173 + (26028949710191249006990085340379180835153342112270780738090609187553041650083746803590971360 : Int) * 3) * (9253739975650218512820629300512402234178929344380972173689851223268761751855746221177426173173 : Int) = (3110608941593597419947199852177846592228129790239261505301374350277140292268665820529399695751 : Int) * 3 * 9253739975650218512820629300512402234178929344380972173689851223268761751855746221177426173173 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082P03LogY ^ 2) * q11EdgeS002G008082P03LogH2)) = N3.frac (3110608941593597419947199852177846592228129790239261505301374350277140292268665820529399695751) (9253739975650218512820629300512402234178929344380972173689851223268761751855746221177426173173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9253739975650218512820629300512402234178929344380972173689851223268761751855746221177426173173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9253739975650218512820629300512402234178929344380972173689851223268761751855746221177426173173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3110608941593597419947199852177846592228129790239261505301374350277140292268665820529399695751 : Int) * 9253739975650218512820629300512402234178929344380972173689851223268761751855746221177426173173 = (3110608941593597419947199852177846592228129790239261505301374350277140292268665820529399695751 : Int) * 9253739975650218512820629300512402234178929344380972173689851223268761751855746221177426173173 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082P03LogY ^ 2) * q11EdgeS002G008082P03LogH2)) = q11EdgeS002G008082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P03LogY ^ 2) 1 4 q11EdgeS002G008082P03LogH2 q11EdgeS002G008082P03LogH1 q11EdgeS002G008082P03LogH2_exact hBridge32
theorem q11EdgeS002G008082P03LogH0_exact : hsum (q11EdgeS002G008082P03LogY ^ 2) 0 6 = q11EdgeS002G008082P03LogH0 := by
  have hBridge1 : q11EdgeS002G008082P03LogY = N3.frac (-29012172215) (245865734729) := rfl
  have hInt2 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29012172215 : Int) * (-29012172215 : Int) * (60449959513830996703441 : Int) = (841706136632818006225 : Int) * 245865734729 * 245865734729 := rfl
  have hBridge6 : (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) = N3.frac (841706136632818006225) (60449959513830996703441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P03LogY ^ 2) = (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) := pow_two q11EdgeS002G008082P03LogY
  have hBridge8 : (q11EdgeS002G008082P03LogY ^ 2) = N3.frac (841706136632818006225) (60449959513830996703441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P03LogH0 = N3.frac (562006425514379388279123888546914155248923830015112390520995057810095680125646998052345449910724278973818184415038268) (559388206879575142363875643841801477753751923654255895529654557558733189857016893974724308531825910756220914990988293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P03LogH1 = N3.frac (3110608941593597419947199852177846592228129790239261505301374350277140292268665820529399695751) (9253739975650218512820629300512402234178929344380972173689851223268761751855746221177426173173) := rfl
  have hInt19 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9253739975650218512820629300512402234178929344380972173689851223268761751855746221177426173173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (559388206879575142363875643841801477753751923654255895529654557558733189857016893974724308531825910756220914990988293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (841706136632818006225 : Int) * (3110608941593597419947199852177846592228129790239261505301374350277140292268665820529399695751 : Int) * (559388206879575142363875643841801477753751923654255895529654557558733189857016893974724308531825910756220914990988293 : Int) = (2618218634804245915248244705112677495171906360856494991340500251362490268630104077621141378898368217597269424049975 : Int) * 60449959513830996703441 * 9253739975650218512820629300512402234178929344380972173689851223268761751855746221177426173173 := rfl
  have hBridge23 : ((q11EdgeS002G008082P03LogY ^ 2) * q11EdgeS002G008082P03LogH1) = N3.frac (2618218634804245915248244705112677495171906360856494991340500251362490268630104077621141378898368217597269424049975) (559388206879575142363875643841801477753751923654255895529654557558733189857016893974724308531825910756220914990988293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (559388206879575142363875643841801477753751923654255895529654557558733189857016893974724308531825910756220914990988293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559388206879575142363875643841801477753751923654255895529654557558733189857016893974724308531825910756220914990988293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 559388206879575142363875643841801477753751923654255895529654557558733189857016893974724308531825910756220914990988293 + (2618218634804245915248244705112677495171906360856494991340500251362490268630104077621141378898368217597269424049975 : Int) * 1) * (559388206879575142363875643841801477753751923654255895529654557558733189857016893974724308531825910756220914990988293 : Int) = (562006425514379388279123888546914155248923830015112390520995057810095680125646998052345449910724278973818184415038268 : Int) * 1 * 559388206879575142363875643841801477753751923654255895529654557558733189857016893974724308531825910756220914990988293 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082P03LogY ^ 2) * q11EdgeS002G008082P03LogH1)) = N3.frac (562006425514379388279123888546914155248923830015112390520995057810095680125646998052345449910724278973818184415038268) (559388206879575142363875643841801477753751923654255895529654557558733189857016893974724308531825910756220914990988293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559388206879575142363875643841801477753751923654255895529654557558733189857016893974724308531825910756220914990988293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559388206879575142363875643841801477753751923654255895529654557558733189857016893974724308531825910756220914990988293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (562006425514379388279123888546914155248923830015112390520995057810095680125646998052345449910724278973818184415038268 : Int) * 559388206879575142363875643841801477753751923654255895529654557558733189857016893974724308531825910756220914990988293 = (562006425514379388279123888546914155248923830015112390520995057810095680125646998052345449910724278973818184415038268 : Int) * 559388206879575142363875643841801477753751923654255895529654557558733189857016893974724308531825910756220914990988293 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082P03LogY ^ 2) * q11EdgeS002G008082P03LogH1)) = q11EdgeS002G008082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P03LogY ^ 2) 0 5 q11EdgeS002G008082P03LogH1 q11EdgeS002G008082P03LogH0 q11EdgeS002G008082P03LogH1_exact hBridge32
theorem q11EdgeS002G008082P03LogP0_exact : (q11EdgeS002G008082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G008082P03LogP0 := by
  have hBridge1 : q11EdgeS002G008082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G008082P03LogP1_exact : (q11EdgeS002G008082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G008082P03LogP1 := by
  have hBridge1 : q11EdgeS002G008082P03LogP1 = N3.frac (841706136632818006225) (60449959513830996703441) := rfl
  have hBridge2 : q11EdgeS002G008082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082P03LogY = N3.frac (-29012172215) (245865734729) := rfl
  have hInt4 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29012172215 : Int) * (-29012172215 : Int) * (60449959513830996703441 : Int) = (841706136632818006225 : Int) * 245865734729 * 245865734729 := rfl
  have hBridge8 : (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) = N3.frac (841706136632818006225) (60449959513830996703441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P03LogY ^ 2) = (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) := pow_two q11EdgeS002G008082P03LogY
  have hBridge10 : (q11EdgeS002G008082P03LogY ^ 2) = N3.frac (841706136632818006225) (60449959513830996703441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (841706136632818006225 : Int) * (60449959513830996703441 : Int) = (841706136632818006225 : Int) * 1 * 60449959513830996703441 := rfl
  have hBridge15 : (q11EdgeS002G008082P03LogP0 * (q11EdgeS002G008082P03LogY ^ 2)) = N3.frac (841706136632818006225) (60449959513830996703441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (841706136632818006225 : Int) * 60449959513830996703441 = (841706136632818006225 : Int) * 60449959513830996703441 := rfl
  have hBridge19 : (q11EdgeS002G008082P03LogP0 * (q11EdgeS002G008082P03LogY ^ 2)) = q11EdgeS002G008082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P03LogY ^ 2) 0 q11EdgeS002G008082P03LogP0 q11EdgeS002G008082P03LogP1 q11EdgeS002G008082P03LogP0_exact hBridge19
theorem q11EdgeS002G008082P03LogP2_exact : (q11EdgeS002G008082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G008082P03LogP2 := by
  have hBridge1 : q11EdgeS002G008082P03LogP2 = N3.frac (708469220445344094022196022202584138750625) (3654197605223806631326580391089595809301240481) := rfl
  have hBridge2 : q11EdgeS002G008082P03LogP1 = N3.frac (841706136632818006225) (60449959513830996703441) := rfl
  have hBridge3 : q11EdgeS002G008082P03LogY = N3.frac (-29012172215) (245865734729) := rfl
  have hInt4 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29012172215 : Int) * (-29012172215 : Int) * (60449959513830996703441 : Int) = (841706136632818006225 : Int) * 245865734729 * 245865734729 := rfl
  have hBridge8 : (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) = N3.frac (841706136632818006225) (60449959513830996703441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P03LogY ^ 2) = (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) := pow_two q11EdgeS002G008082P03LogY
  have hBridge10 : (q11EdgeS002G008082P03LogY ^ 2) = N3.frac (841706136632818006225) (60449959513830996703441) := hBridge9.trans hBridge8
  have hInt11 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3654197605223806631326580391089595809301240481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (841706136632818006225 : Int) * (841706136632818006225 : Int) * (3654197605223806631326580391089595809301240481 : Int) = (708469220445344094022196022202584138750625 : Int) * 60449959513830996703441 * 60449959513830996703441 := rfl
  have hBridge15 : (q11EdgeS002G008082P03LogP1 * (q11EdgeS002G008082P03LogY ^ 2)) = N3.frac (708469220445344094022196022202584138750625) (3654197605223806631326580391089595809301240481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3654197605223806631326580391089595809301240481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3654197605223806631326580391089595809301240481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (708469220445344094022196022202584138750625 : Int) * 3654197605223806631326580391089595809301240481 = (708469220445344094022196022202584138750625 : Int) * 3654197605223806631326580391089595809301240481 := rfl
  have hBridge19 : (q11EdgeS002G008082P03LogP1 * (q11EdgeS002G008082P03LogY ^ 2)) = q11EdgeS002G008082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P03LogY ^ 2) 1 q11EdgeS002G008082P03LogP1 q11EdgeS002G008082P03LogP2 q11EdgeS002G008082P03LogP1_exact hBridge19
theorem q11EdgeS002G008082P03LogP3_exact : (q11EdgeS002G008082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G008082P03LogP3 := by
  have hBridge1 : q11EdgeS002G008082P03LogP3 = N3.frac (596322890464314856123845968245912332309041564061979274972640625) (220896097291317294331095682153751396173469382544729105078422981195121) := rfl
  have hBridge2 : q11EdgeS002G008082P03LogP2 = N3.frac (708469220445344094022196022202584138750625) (3654197605223806631326580391089595809301240481) := rfl
  have hBridge3 : q11EdgeS002G008082P03LogY = N3.frac (-29012172215) (245865734729) := rfl
  have hInt4 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29012172215 : Int) * (-29012172215 : Int) * (60449959513830996703441 : Int) = (841706136632818006225 : Int) * 245865734729 * 245865734729 := rfl
  have hBridge8 : (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) = N3.frac (841706136632818006225) (60449959513830996703441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P03LogY ^ 2) = (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) := pow_two q11EdgeS002G008082P03LogY
  have hBridge10 : (q11EdgeS002G008082P03LogY ^ 2) = N3.frac (841706136632818006225) (60449959513830996703441) := hBridge9.trans hBridge8
  have hInt11 : (3654197605223806631326580391089595809301240481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (220896097291317294331095682153751396173469382544729105078422981195121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (708469220445344094022196022202584138750625 : Int) * (841706136632818006225 : Int) * (220896097291317294331095682153751396173469382544729105078422981195121 : Int) = (596322890464314856123845968245912332309041564061979274972640625 : Int) * 3654197605223806631326580391089595809301240481 * 60449959513830996703441 := rfl
  have hBridge15 : (q11EdgeS002G008082P03LogP2 * (q11EdgeS002G008082P03LogY ^ 2)) = N3.frac (596322890464314856123845968245912332309041564061979274972640625) (220896097291317294331095682153751396173469382544729105078422981195121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (220896097291317294331095682153751396173469382544729105078422981195121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (220896097291317294331095682153751396173469382544729105078422981195121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (596322890464314856123845968245912332309041564061979274972640625 : Int) * 220896097291317294331095682153751396173469382544729105078422981195121 = (596322890464314856123845968245912332309041564061979274972640625 : Int) * 220896097291317294331095682153751396173469382544729105078422981195121 := rfl
  have hBridge19 : (q11EdgeS002G008082P03LogP2 * (q11EdgeS002G008082P03LogY ^ 2)) = q11EdgeS002G008082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P03LogY ^ 2) 2 q11EdgeS002G008082P03LogP2 q11EdgeS002G008082P03LogP3 q11EdgeS002G008082P03LogP2_exact hBridge19
theorem q11EdgeS002G008082P03LogP4_exact : (q11EdgeS002G008082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G008082P03LogP4 := by
  have hBridge1 : q11EdgeS002G008082P03LogP4 = N3.frac (501928636318433566045355119154385504326974235387952373159660183300832481735937890625) (13353160138023403337403505484144880568800763844705587552222007537184360392288234085393111361) := rfl
  have hBridge2 : q11EdgeS002G008082P03LogP3 = N3.frac (596322890464314856123845968245912332309041564061979274972640625) (220896097291317294331095682153751396173469382544729105078422981195121) := rfl
  have hBridge3 : q11EdgeS002G008082P03LogY = N3.frac (-29012172215) (245865734729) := rfl
  have hInt4 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29012172215 : Int) * (-29012172215 : Int) * (60449959513830996703441 : Int) = (841706136632818006225 : Int) * 245865734729 * 245865734729 := rfl
  have hBridge8 : (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) = N3.frac (841706136632818006225) (60449959513830996703441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P03LogY ^ 2) = (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) := pow_two q11EdgeS002G008082P03LogY
  have hBridge10 : (q11EdgeS002G008082P03LogY ^ 2) = N3.frac (841706136632818006225) (60449959513830996703441) := hBridge9.trans hBridge8
  have hInt11 : (220896097291317294331095682153751396173469382544729105078422981195121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13353160138023403337403505484144880568800763844705587552222007537184360392288234085393111361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (596322890464314856123845968245912332309041564061979274972640625 : Int) * (841706136632818006225 : Int) * (13353160138023403337403505484144880568800763844705587552222007537184360392288234085393111361 : Int) = (501928636318433566045355119154385504326974235387952373159660183300832481735937890625 : Int) * 220896097291317294331095682153751396173469382544729105078422981195121 * 60449959513830996703441 := rfl
  have hBridge15 : (q11EdgeS002G008082P03LogP3 * (q11EdgeS002G008082P03LogY ^ 2)) = N3.frac (501928636318433566045355119154385504326974235387952373159660183300832481735937890625) (13353160138023403337403505484144880568800763844705587552222007537184360392288234085393111361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13353160138023403337403505484144880568800763844705587552222007537184360392288234085393111361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13353160138023403337403505484144880568800763844705587552222007537184360392288234085393111361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (501928636318433566045355119154385504326974235387952373159660183300832481735937890625 : Int) * 13353160138023403337403505484144880568800763844705587552222007537184360392288234085393111361 = (501928636318433566045355119154385504326974235387952373159660183300832481735937890625 : Int) * 13353160138023403337403505484144880568800763844705587552222007537184360392288234085393111361 := rfl
  have hBridge19 : (q11EdgeS002G008082P03LogP3 * (q11EdgeS002G008082P03LogY ^ 2)) = q11EdgeS002G008082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P03LogY ^ 2) 3 q11EdgeS002G008082P03LogP3 q11EdgeS002G008082P03LogP4 q11EdgeS002G008082P03LogP3_exact hBridge19
theorem q11EdgeS002G008082P03LogP5_exact : (q11EdgeS002G008082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G008082P03LogP5 := by
  have hBridge1 : q11EdgeS002G008082P03LogP5 = N3.frac (422476413340967461351000911571195894726844307053184799089395544127348794580197704728814317875744619140625) (807197989725216655647728201791921324319988345821437078686370212927464920428595806601333778545203334424561204893201) := rfl
  have hBridge2 : q11EdgeS002G008082P03LogP4 = N3.frac (501928636318433566045355119154385504326974235387952373159660183300832481735937890625) (13353160138023403337403505484144880568800763844705587552222007537184360392288234085393111361) := rfl
  have hBridge3 : q11EdgeS002G008082P03LogY = N3.frac (-29012172215) (245865734729) := rfl
  have hInt4 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29012172215 : Int) * (-29012172215 : Int) * (60449959513830996703441 : Int) = (841706136632818006225 : Int) * 245865734729 * 245865734729 := rfl
  have hBridge8 : (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) = N3.frac (841706136632818006225) (60449959513830996703441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P03LogY ^ 2) = (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) := pow_two q11EdgeS002G008082P03LogY
  have hBridge10 : (q11EdgeS002G008082P03LogY ^ 2) = N3.frac (841706136632818006225) (60449959513830996703441) := hBridge9.trans hBridge8
  have hInt11 : (13353160138023403337403505484144880568800763844705587552222007537184360392288234085393111361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (807197989725216655647728201791921324319988345821437078686370212927464920428595806601333778545203334424561204893201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (501928636318433566045355119154385504326974235387952373159660183300832481735937890625 : Int) * (841706136632818006225 : Int) * (807197989725216655647728201791921324319988345821437078686370212927464920428595806601333778545203334424561204893201 : Int) = (422476413340967461351000911571195894726844307053184799089395544127348794580197704728814317875744619140625 : Int) * 13353160138023403337403505484144880568800763844705587552222007537184360392288234085393111361 * 60449959513830996703441 := rfl
  have hBridge15 : (q11EdgeS002G008082P03LogP4 * (q11EdgeS002G008082P03LogY ^ 2)) = N3.frac (422476413340967461351000911571195894726844307053184799089395544127348794580197704728814317875744619140625) (807197989725216655647728201791921324319988345821437078686370212927464920428595806601333778545203334424561204893201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (807197989725216655647728201791921324319988345821437078686370212927464920428595806601333778545203334424561204893201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (807197989725216655647728201791921324319988345821437078686370212927464920428595806601333778545203334424561204893201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (422476413340967461351000911571195894726844307053184799089395544127348794580197704728814317875744619140625 : Int) * 807197989725216655647728201791921324319988345821437078686370212927464920428595806601333778545203334424561204893201 = (422476413340967461351000911571195894726844307053184799089395544127348794580197704728814317875744619140625 : Int) * 807197989725216655647728201791921324319988345821437078686370212927464920428595806601333778545203334424561204893201 := rfl
  have hBridge19 : (q11EdgeS002G008082P03LogP4 * (q11EdgeS002G008082P03LogY ^ 2)) = q11EdgeS002G008082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P03LogY ^ 2) 4 q11EdgeS002G008082P03LogP4 q11EdgeS002G008082P03LogP5 q11EdgeS002G008082P03LogP4_exact hBridge19
theorem q11EdgeS002G008082P03LogP6_exact : (q11EdgeS002G008082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G008082P03LogP6 := by
  have hBridge1 : q11EdgeS002G008082P03LogP6 = N3.frac (355600989691715253963000337015809127218236615403280329110859551619276729585423823844757024733478262446009196546842285400390625) (48795085798535115697544289819022707115894491211073255470469227496012022615317203707417537536971194362402108292294349372940301989474204641) := rfl
  have hBridge2 : q11EdgeS002G008082P03LogP5 = N3.frac (422476413340967461351000911571195894726844307053184799089395544127348794580197704728814317875744619140625) (807197989725216655647728201791921324319988345821437078686370212927464920428595806601333778545203334424561204893201) := rfl
  have hBridge3 : q11EdgeS002G008082P03LogY = N3.frac (-29012172215) (245865734729) := rfl
  have hInt4 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29012172215 : Int) * (-29012172215 : Int) * (60449959513830996703441 : Int) = (841706136632818006225 : Int) * 245865734729 * 245865734729 := rfl
  have hBridge8 : (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) = N3.frac (841706136632818006225) (60449959513830996703441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P03LogY ^ 2) = (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) := pow_two q11EdgeS002G008082P03LogY
  have hBridge10 : (q11EdgeS002G008082P03LogY ^ 2) = N3.frac (841706136632818006225) (60449959513830996703441) := hBridge9.trans hBridge8
  have hInt11 : (807197989725216655647728201791921324319988345821437078686370212927464920428595806601333778545203334424561204893201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48795085798535115697544289819022707115894491211073255470469227496012022615317203707417537536971194362402108292294349372940301989474204641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (422476413340967461351000911571195894726844307053184799089395544127348794580197704728814317875744619140625 : Int) * (841706136632818006225 : Int) * (48795085798535115697544289819022707115894491211073255470469227496012022615317203707417537536971194362402108292294349372940301989474204641 : Int) = (355600989691715253963000337015809127218236615403280329110859551619276729585423823844757024733478262446009196546842285400390625 : Int) * 807197989725216655647728201791921324319988345821437078686370212927464920428595806601333778545203334424561204893201 * 60449959513830996703441 := rfl
  have hBridge15 : (q11EdgeS002G008082P03LogP5 * (q11EdgeS002G008082P03LogY ^ 2)) = N3.frac (355600989691715253963000337015809127218236615403280329110859551619276729585423823844757024733478262446009196546842285400390625) (48795085798535115697544289819022707115894491211073255470469227496012022615317203707417537536971194362402108292294349372940301989474204641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48795085798535115697544289819022707115894491211073255470469227496012022615317203707417537536971194362402108292294349372940301989474204641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48795085798535115697544289819022707115894491211073255470469227496012022615317203707417537536971194362402108292294349372940301989474204641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (355600989691715253963000337015809127218236615403280329110859551619276729585423823844757024733478262446009196546842285400390625 : Int) * 48795085798535115697544289819022707115894491211073255470469227496012022615317203707417537536971194362402108292294349372940301989474204641 = (355600989691715253963000337015809127218236615403280329110859551619276729585423823844757024733478262446009196546842285400390625 : Int) * 48795085798535115697544289819022707115894491211073255470469227496012022615317203707417537536971194362402108292294349372940301989474204641 := rfl
  have hBridge19 : (q11EdgeS002G008082P03LogP5 * (q11EdgeS002G008082P03LogY ^ 2)) = q11EdgeS002G008082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P03LogY ^ 2) 5 q11EdgeS002G008082P03LogP5 q11EdgeS002G008082P03LogP6 q11EdgeS002G008082P03LogP5_exact hBridge19
def q11EdgeS002G008082P03LogPositive : QI := ⟨((631773683323 : Rat) / 549755813888), ((1263547366653 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G008082P03LogPositive_exact : logPos q11EdgeS002G008082P03LogArgument q11EdgeS002G008082P03LogK = q11EdgeS002G008082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G008082P03LogArgument q11EdgeS002G008082P03LogK q11EdgeS002G008082P03LogDown q11EdgeS002G008082P03LogUp q11EdgeS002G008082P03LogY q11EdgeS002G008082P03LogH0 q11EdgeS002G008082P03LogP6 q11EdgeS002G008082P03LogPositive
    q11EdgeS002G008082P03LogDown_exact q11EdgeS002G008082P03LogUp_exact q11EdgeS002G008082P03LogY_exact q11EdgeS002G008082P03LogH0_exact q11EdgeS002G008082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P03LogDown = N3.frac (108426781257) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G008082P03LogUp = N3.frac (867414250057) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G008082P03LogY = N3.frac (-29012172215) (245865734729) := rfl
  have hBridge7 : q11EdgeS002G008082P03LogH0 = N3.frac (562006425514379388279123888546914155248923830015112390520995057810095680125646998052345449910724278973818184415038268) (559388206879575142363875643841801477753751923654255895529654557558733189857016893974724308531825910756220914990988293) := rfl
  have hBridge8 : q11EdgeS002G008082P03LogP6 = N3.frac (355600989691715253963000337015809127218236615403280329110859551619276729585423823844757024733478262446009196546842285400390625) (48795085798535115697544289819022707115894491211073255470469227496012022615317203707417537536971194362402108292294349372940301989474204641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (108426781257 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108426781256 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G008082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (245865734729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245865734728 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-29012172215 : Int) * 1 < (0 : Int) * 245865734729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29012172214 rfl
  have hBridge16 : q11EdgeS002G008082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G008082P03LogY) = N3.frac (29012172215) (245865734729) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-29012172215) (245865734729))
  have hInt18 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (559388206879575142363875643841801477753751923654255895529654557558733189857016893974724308531825910756220914990988293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (137534392483184594800659059041152444570884165245650740322178384401741356294673309093261085272393860827997839271695987072282527597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-29012172215 : Int) * (562006425514379388279123888546914155248923830015112390520995057810095680125646998052345449910724278973818184415038268 : Int) * (137534392483184594800659059041152444570884165245650740322178384401741356294673309093261085272393860827997839271695987072282527597 : Int) = (-16305027202959744771600294743843539578903024349815826726375442190350376637432823545792415777481589156970116642347719267031323620 : Int) * 245865734729 * 559388206879575142363875643841801477753751923654255895529654557558733189857016893974724308531825910756220914990988293 := rfl
  have hBridge22 : (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogH0) = N3.frac (-16305027202959744771600294743843539578903024349815826726375442190350376637432823545792415777481589156970116642347719267031323620) (137534392483184594800659059041152444570884165245650740322178384401741356294673309093261085272393860827997839271695987072282527597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (137534392483184594800659059041152444570884165245650740322178384401741356294673309093261085272393860827997839271695987072282527597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (137534392483184594800659059041152444570884165245650740322178384401741356294673309093261085272393860827997839271695987072282527597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16305027202959744771600294743843539578903024349815826726375442190350376637432823545792415777481589156970116642347719267031323620 : Int) * (137534392483184594800659059041152444570884165245650740322178384401741356294673309093261085272393860827997839271695987072282527597 : Int) = (-32610054405919489543200589487687079157806048699631653452750884380700753274865647091584831554963178313940233284695438534062647240 : Int) * 1 * 137534392483184594800659059041152444570884165245650740322178384401741356294673309093261085272393860827997839271695987072282527597 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogH0)) = N3.frac (-32610054405919489543200589487687079157806048699631653452750884380700753274865647091584831554963178313940233284695438534062647240) (137534392483184594800659059041152444570884165245650740322178384401741356294673309093261085272393860827997839271695987072282527597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48795085798535115697544289819022707115894491211073255470469227496012022615317203707417537536971194362402108292294349372940301989474204641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11997039621021429892883748157372532325783975635654158976888835180692044857732328418917975613707359703220657048623573697712987779697215748452366677289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29012172215 : Int) * (355600989691715253963000337015809127218236615403280329110859551619276729585423823844757024733478262446009196546842285400390625 : Int) * (11997039621021429892883748157372532325783975635654158976888835180692044857732328418917975613707359703220657048623573697712987779697215748452366677289 : Int) = (10316757152760482706717027015605693576424324574698690584086135138256138592474301531147914226398685826042585949690771698480313040771484375 : Int) * 245865734729 * 48795085798535115697544289819022707115894491211073255470469227496012022615317203707417537536971194362402108292294349372940301989474204641 := rfl
  have hBridge32 : ((-q11EdgeS002G008082P03LogY) * q11EdgeS002G008082P03LogP6) = N3.frac (10316757152760482706717027015605693576424324574698690584086135138256138592474301531147914226398685826042585949690771698480313040771484375) (11997039621021429892883748157372532325783975635654158976888835180692044857732328418917975613707359703220657048623573697712987779697215748452366677289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (245865734729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-29012172215 : Int) * (-29012172215 : Int) * (60449959513830996703441 : Int) = (841706136632818006225 : Int) * 245865734729 * 245865734729 := rfl
  have hBridge37 : (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) = N3.frac (841706136632818006225) (60449959513830996703441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G008082P03LogY ^ 2) = (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogY) := pow_two q11EdgeS002G008082P03LogY
  have hBridge39 : (q11EdgeS002G008082P03LogY ^ 2) = N3.frac (841706136632818006225) (60449959513830996703441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 60449959513830996703441 - (841706136632818006225 : Int) * 1) * (60449959513830996703441 : Int) = (59608253377198178697216 : Int) * 1 * 60449959513830996703441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G008082P03LogY ^ 2)) = N3.frac (59608253377198178697216) (60449959513830996703441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11997039621021429892883748157372532325783975635654158976888835180692044857732328418917975613707359703220657048623573697712987779697215748452366677289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (60449959513830996703441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (11829992662650343326790005114141202086007468075723229801451178179420921440641288948661489367283241684991058468606500099225484836526365186741202059264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (59608253377198178697216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10316757152760482706717027015605693576424324574698690584086135138256138592474301531147914226398685826042585949690771698480313040771484375 : Int) * 60449959513830996703441 * (11829992662650343326790005114141202086007468075723229801451178179420921440641288948661489367283241684991058468606500099225484836526365186741202059264 : Int) = (10316757152760482706717027015605693576424324574698690584086135138256138592474301531147914226398685826042585949690771698480313040771484375 : Int) * 11997039621021429892883748157372532325783975635654158976888835180692044857732328418917975613707359703220657048623573697712987779697215748452366677289 * (59608253377198178697216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G008082P03LogY) * q11EdgeS002G008082P03LogP6) / ((1 : Rat) - (q11EdgeS002G008082P03LogY ^ 2))) = N3.frac (10316757152760482706717027015605693576424324574698690584086135138256138592474301531147914226398685826042585949690771698480313040771484375) (11829992662650343326790005114141202086007468075723229801451178179420921440641288948661489367283241684991058468606500099225484836526365186741202059264) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11829992662650343326790005114141202086007468075723229801451178179420921440641288948661489367283241684991058468606500099225484836526365186741202059264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5914996331325171663395002557070601043003734037861614900725589089710460720320644474330744683641620842495529234303250049612742418263182593370601029632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10316757152760482706717027015605693576424324574698690584086135138256138592474301531147914226398685826042585949690771698480313040771484375 : Int) * (5914996331325171663395002557070601043003734037861614900725589089710460720320644474330744683641620842495529234303250049612742418263182593370601029632 : Int) = (10316757152760482706717027015605693576424324574698690584086135138256138592474301531147914226398685826042585949690771698480313040771484375 : Int) * 1 * 11829992662650343326790005114141202086007468075723229801451178179420921440641288948661489367283241684991058468606500099225484836526365186741202059264 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G008082P03LogY) * q11EdgeS002G008082P03LogP6) / ((1 : Rat) - (q11EdgeS002G008082P03LogY ^ 2)))) = N3.frac (10316757152760482706717027015605693576424324574698690584086135138256138592474301531147914226398685826042585949690771698480313040771484375) (5914996331325171663395002557070601043003734037861614900725589089710460720320644474330744683641620842495529234303250049612742418263182593370601029632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G008082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G008082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G008082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G008082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((867414250057 : Int) * 137438953472 - (108426781257 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G008082P03LogUp - q11EdgeS002G008082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (867414250056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (108426781257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (867414250056 : Int) = (1 : Int) * 1099511627776 * (108426781257 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G008082P03LogUp - q11EdgeS002G008082P03LogDown) / q11EdgeS002G008082P03LogDown) = N3.frac (1) (867414250056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (137534392483184594800659059041152444570884165245650740322178384401741356294673309093261085272393860827997839271695987072282527597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5914996331325171663395002557070601043003734037861614900725589089710460720320644474330744683641620842495529234303250049612742418263182593370601029632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1366364152536114654244245590683308840933862562746033042067611079723116426394068873570402021921214414616467253124050761460543498618795179068608837844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-32610054405919489543200589487687079157806048699631653452750884380700753274865647091584831554963178313940233284695438534062647240 : Int) * 5914996331325171663395002557070601043003734037861614900725589089710460720320644474330744683641620842495529234303250049612742418263182593370601029632 - (10316757152760482706717027015605693576424324574698690584086135138256138592474301531147914226398685826042585949690771698480313040771484375 : Int) * 137534392483184594800659059041152444570884165245650740322178384401741356294673309093261085272393860827997839271695987072282527597) * (1366364152536114654244245590683308840933862562746033042067611079723116426394068873570402021921214414616467253124050761460543498618795179068608837844992 : Int) = (-323971397614427630810939460004263177224470209971389891441610275159254628633756023969097310873054024219113177600102846570809198981233630604043442571265 : Int) * 137534392483184594800659059041152444570884165245650740322178384401741356294673309093261085272393860827997839271695987072282527597 * 5914996331325171663395002557070601043003734037861614900725589089710460720320644474330744683641620842495529234303250049612742418263182593370601029632 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P03LogY) * q11EdgeS002G008082P03LogP6) / ((1 : Rat) - (q11EdgeS002G008082P03LogY ^ 2))))) = N3.frac (-323971397614427630810939460004263177224470209971389891441610275159254628633756023969097310873054024219113177600102846570809198981233630604043442571265) (1366364152536114654244245590683308840933862562746033042067611079723116426394068873570402021921214414616467253124050761460543498618795179068608837844992) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G008082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1366364152536114654244245590683308840933862562746033042067611079723116426394068873570402021921214414616467253124050761460543498618795179068608837844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (651533199565942122575876994458822651354724198697105904611402072774465764233622013840867052994353492077096582948708897333404301938436116728119296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-323971397614427630810939460004263177224470209971389891441610275159254628633756023969097310873054024219113177600102846570809198981233630604043442571265 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1366364152536114654244245590683308840933862562746033042067611079723116426394068873570402021921214414616467253124050761460543498618795179068608837844992) * (651533199565942122575876994458822651354724198697105904611402072774465764233622013840867052994353492077096582948708897333404301938436116728119296000000000000000000000 : Int) = (748735200063107589253173673386783864132922743113874646668396854970035820884157446404737699994514804129557887510346255904978247980855413663929462304135398389258217739 : Int) * 1366364152536114654244245590683308840933862562746033042067611079723116426394068873570402021921214414616467253124050761460543498618795179068608837844992 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P03LogY) * q11EdgeS002G008082P03LogP6) / ((1 : Rat) - (q11EdgeS002G008082P03LogY ^ 2))))) + ((q11EdgeS002G008082P03LogK : Rat) * L2.lo)) = N3.frac (748735200063107589253173673386783864132922743113874646668396854970035820884157446404737699994514804129557887510346255904978247980855413663929462304135398389258217739) (651533199565942122575876994458822651354724198697105904611402072774465764233622013840867052994353492077096582948708897333404301938436116728119296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (137534392483184594800659059041152444570884165245650740322178384401741356294673309093261085272393860827997839271695987072282527597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5914996331325171663395002557070601043003734037861614900725589089710460720320644474330744683641620842495529234303250049612742418263182593370601029632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1366364152536114654244245590683308840933862562746033042067611079723116426394068873570402021921214414616467253124050761460543498618795179068608837844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-32610054405919489543200589487687079157806048699631653452750884380700753274865647091584831554963178313940233284695438534062647240 : Int) * 5914996331325171663395002557070601043003734037861614900725589089710460720320644474330744683641620842495529234303250049612742418263182593370601029632 + (10316757152760482706717027015605693576424324574698690584086135138256138592474301531147914226398685826042585949690771698480313040771484375 : Int) * 137534392483184594800659059041152444570884165245650740322178384401741356294673309093261085272393860827997839271695987072282527597) * (1366364152536114654244245590683308840933862562746033042067611079723116426394068873570402021921214414616467253124050761460543498618795179068608837844992 : Int) = (-323971397609661289006364116993759910743260379539081853488099480109406834199881687939374183565663687846516984748471171862052062456535725979207016790015 : Int) * 137534392483184594800659059041152444570884165245650740322178384401741356294673309093261085272393860827997839271695987072282527597 * 5914996331325171663395002557070601043003734037861614900725589089710460720320644474330744683641620842495529234303250049612742418263182593370601029632 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P03LogY) * q11EdgeS002G008082P03LogP6) / ((1 : Rat) - (q11EdgeS002G008082P03LogY ^ 2))))) = N3.frac (-323971397609661289006364116993759910743260379539081853488099480109406834199881687939374183565663687846516984748471171862052062456535725979207016790015) (1366364152536114654244245590683308840933862562746033042067611079723116426394068873570402021921214414616467253124050761460543498618795179068608837844992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1366364152536114654244245590683308840933862562746033042067611079723116426394068873570402021921214414616467253124050761460543498618795179068608837844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (867414250056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1366364152536114654244245590683308840933862562746033042067611079723116426394068873570402021921214414616467253124050761460543498618795179068608837844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-323971397609661289006364116993759910743260379539081853488099480109406834199881687939374183565663687846516984748471171862052062456535725979207016790015 : Int) * 867414250056 + (1 : Int) * 1366364152536114654244245590683308840933862562746033042067611079723116426394068873570402021921214414616467253124050761460543498618795179068608837844992) * (1366364152536114654244245590683308840933862562746033042067611079723116426394068873570402021921214414616467253124050761460543498618795179068608837844992 : Int) = (-323971397608086073758922767488160331282386025225528786172007934146948315094592099537410701961504605779225254391438035326503799195389346661603463542783 : Int) * 1366364152536114654244245590683308840933862562746033042067611079723116426394068873570402021921214414616467253124050761460543498618795179068608837844992 * 867414250056 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P03LogY) * q11EdgeS002G008082P03LogP6) / ((1 : Rat) - (q11EdgeS002G008082P03LogY ^ 2))))) + ((q11EdgeS002G008082P03LogUp - q11EdgeS002G008082P03LogDown) / q11EdgeS002G008082P03LogDown)) = N3.frac (-323971397608086073758922767488160331282386025225528786172007934146948315094592099537410701961504605779225254391438035326503799195389346661603463542783) (1366364152536114654244245590683308840933862562746033042067611079723116426394068873570402021921214414616467253124050761460543498618795179068608837844992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G008082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1366364152536114654244245590683308840933862562746033042067611079723116426394068873570402021921214414616467253124050761460543498618795179068608837844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (651533199565942122575876994458822651354724198697105904611402072774465764233622013840867052994353492077096582948708897333404301938436116728119296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-323971397608086073758922767488160331282386025225528786172007934146948315094592099537410701961504605779225254391438035326503799195389346661603463542783 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1366364152536114654244245590683308840933862562746033042067611079723116426394068873570402021921214414616467253124050761460543498618795179068608837844992) * (651533199565942122575876994458822651354724198697105904611402072774465764233622013840867052994353492077096582948708897333404301938436116728119296000000000000000000000 : Int) = (748735200066131479297743366390044989340143142935741503697105344453772993784976817910061511413209088657827048378279166859233511448688162775754006269341349297030862581 : Int) * 1366364152536114654244245590683308840933862562746033042067611079723116426394068873570402021921214414616467253124050761460543498618795179068608837844992 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P03LogY) * q11EdgeS002G008082P03LogP6) / ((1 : Rat) - (q11EdgeS002G008082P03LogY ^ 2))))) + ((q11EdgeS002G008082P03LogUp - q11EdgeS002G008082P03LogDown) / q11EdgeS002G008082P03LogDown)) + ((q11EdgeS002G008082P03LogK : Rat) * L2.hi)) = N3.frac (748735200066131479297743366390044989340143142935741503697105344453772993784976817910061511413209088657827048378279166859233511448688162775754006269341349297030862581) (651533199565942122575876994458822651354724198697105904611402072774465764233622013840867052994353492077096582948708897333404301938436116728119296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (651533199565942122575876994458822651354724198697105904611402072774465764233622013840867052994353492077096582948708897333404301938436116728119296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1263547366646 : Int) * 651533199565942122575876994458822651354724198697105904611402072774465764233622013840867052994353492077096582948708897333404301938436116728119296000000000000000000000 ≤ (748735200063107589253173673386783864132922743113874646668396854970035820884157446404737699994514804129557887510346255904978247980855413663929462304135398389258217739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587484175979067127073602297483582418246777735671124304380813658493341503581698530885434538550387497474678960216308214544092659215509313524942243275551459392528318464 rfl
  have hInt115 : (748735200063107589253173673386783864132922743113874646668396854970035820884157446404737699994514804129557887510346255904978247980855413663929462304135398389258217739 : Int) * 1099511627776 < ((1263547366646 : Int)+1) * 651533199565942122575876994458822651354724198697105904611402072774465764233622013840867052994353492077096582948708897333404301938436116728119296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64049023586874995502274696975240233107946463025981600230588414281124260651923482955432514443965994602417622732400682789311642722926803203177052724448540607471681535 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P03LogY) * q11EdgeS002G008082P03LogP6) / ((1 : Rat) - (q11EdgeS002G008082P03LogY ^ 2))))) + ((q11EdgeS002G008082P03LogK : Rat) * L2.lo))) = N3.frac (1263547366646) 1099511627776 := root129_rdn_cert (1263547366646 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (651533199565942122575876994458822651354724198697105904611402072774465764233622013840867052994353492077096582948708897333404301938436116728119296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1263547366653 : Int)-1) * 651533199565942122575876994458822651354724198697105904611402072774465764233622013840867052994353492077096582948708897333404301938436116728119296000000000000000000000 < (748735200066131479297743366390044989340143142935741503697105344453772993784976817910061511413209088657827048378279166859233511448688162775754006269341349297030862581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3087243703878735110578183702893626652800954268826911966438077786809886151821790781240878769183898774615346199321039876199438448115197648699056962597040144678649855 rfl
  have hInt119 : (748735200066131479297743366390044989340143142935741503697105344453772993784976817910061511413209088657827048378279166859233511448688162775754006269341349297030862581 : Int) * 1099511627776 ≤ (1263547366653 : Int) * 651533199565942122575876994458822651354724198697105904611402072774465764233622013840867052994353492077096582948708897333404301938436116728119296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 648445955862063387465298810755929024701923244428278992644963994987655878081800223059626174225169593302481236749387857457204863490320919079420239037402959855321350144 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P03LogY) * q11EdgeS002G008082P03LogP6) / ((1 : Rat) - (q11EdgeS002G008082P03LogY ^ 2))))) + ((q11EdgeS002G008082P03LogUp - q11EdgeS002G008082P03LogDown) / q11EdgeS002G008082P03LogDown)) + ((q11EdgeS002G008082P03LogK : Rat) * L2.hi))) = N3.frac (1263547366653) 1099511627776 := root129_rup_cert (1263547366653 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G008082P03LogPositive.lo = N3.frac (631773683323) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G008082P03LogPositive.hi = N3.frac (1263547366653) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1263547366646 : Int) * 549755813888 = (631773683323 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P03LogY) * q11EdgeS002G008082P03LogP6) / ((1 : Rat) - (q11EdgeS002G008082P03LogY ^ 2))))) + ((q11EdgeS002G008082P03LogK : Rat) * L2.lo))) = q11EdgeS002G008082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1263547366653 : Int) * 1099511627776 = (1263547366653 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G008082P03LogY * q11EdgeS002G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P03LogY) * q11EdgeS002G008082P03LogP6) / ((1 : Rat) - (q11EdgeS002G008082P03LogY ^ 2))))) + ((q11EdgeS002G008082P03LogUp - q11EdgeS002G008082P03LogDown) / q11EdgeS002G008082P03LogDown)) + ((q11EdgeS002G008082P03LogK : Rat) * L2.hi))) = q11EdgeS002G008082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G008082P03LogValue : QI := ⟨((631773683323 : Rat) / 549755813888), ((1263547366653 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G008082P03LogValue_exact : logI q11EdgeS002G008082P03LogArgument = q11EdgeS002G008082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G008082P03LogArgument q11EdgeS002G008082P03LogK q11EdgeS002G008082P03LogPositive q11EdgeS002G008082P03LogValue q11EdgeS002G008082P03LogK_exact q11EdgeS002G008082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P03LogArgument = N3.frac (4976360722976152730626484797843378827100161) (1576976190605023776542869006013326876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576976190605023776542869006013326876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576976190605023776542869006013326876562499 rfl
  have hInt7 : (0 : Int) * 1576976190605023776542869006013326876562500 < (4976360722976152730626484797843378827100161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4976360722976152730626484797843378827100160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G008082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082P03LogPositive.lo = N3.frac (631773683323) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G008082P03LogPositive.hi = N3.frac (1263547366653) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G008082P03LogValue.lo = N3.frac (631773683323) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G008082P03LogValue.hi = N3.frac (1263547366653) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (631773683323 : Int) * 549755813888 = (631773683323 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G008082P03LogPositive.lo = q11EdgeS002G008082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1263547366653 : Int) * 1099511627776 = (1263547366653 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G008082P03LogPositive.hi = q11EdgeS002G008082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G008082P03AtanMagnitude : Rat := ((740757190598367532373 : Rat) / 64867201237500000000)
def q11EdgeS002G008082P03AtanReduced : Rat := ((64867201237500000000 : Rat) / 740757190598367532373)
def q11EdgeS002G008082P03AtanRatio : Rat := ((64867201237500000000 : Rat) / 740757190598367532373)
def q11EdgeS002G008082P03AtanDown : Rat := ((96282888545 : Rat) / 1099511627776)
def q11EdgeS002G008082P03AtanUp : Rat := ((48141444273 : Rat) / 549755813888)
def q11EdgeS002G008082P03AtanIndex : Nat := 0
theorem q11EdgeS002G008082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G008082P03AtanArgument = q11EdgeS002G008082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G008082P03AtanArgument = N3.frac (740757190598367532373) (64867201237500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (64867201237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64867201237499999999 rfl
  have hInt5 : (0 : Int) * 64867201237500000000 ≤ (740757190598367532373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 740757190598367532373 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G008082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G008082P03AtanMagnitude = N3.frac (740757190598367532373) (64867201237500000000) := rfl
  have hInt8 : (64867201237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64867201237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (740757190598367532373 : Int) * 64867201237500000000 = (740757190598367532373 : Int) * 64867201237500000000 := rfl
  have hBridge11 : q11EdgeS002G008082P03AtanArgument = q11EdgeS002G008082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G008082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G008082P03AtanMagnitude = q11EdgeS002G008082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G008082P03AtanMagnitude = N3.frac (740757190598367532373) (64867201237500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (64867201237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64867201237499999999 rfl
  have hInt5 : (1 : Int) * 64867201237500000000 < (740757190598367532373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 675889989360867532372 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G008082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (64867201237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (740757190598367532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (740757190598367532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 64867201237500000000 * (740757190598367532373 : Int) = (64867201237500000000 : Int) * 1 * (740757190598367532373 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G008082P03AtanMagnitude) = N3.frac (64867201237500000000) (740757190598367532373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G008082P03AtanReduced = N3.frac (64867201237500000000) (740757190598367532373) := rfl
  have hInt14 : (740757190598367532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (740757190598367532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (64867201237500000000 : Int) * 740757190598367532373 = (64867201237500000000 : Int) * 740757190598367532373 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G008082P03AtanMagnitude) = q11EdgeS002G008082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G008082P03AtanIndex_exact : atIdx q11EdgeS002G008082P03AtanReduced = q11EdgeS002G008082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G008082P03AtanReduced = N3.frac (64867201237500000000) (740757190598367532373) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (740757190598367532373 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 740757190598367532372 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (64867201237500000000 : Int) * 8 < (1 : Int) * 740757190598367532373 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221819580698367532372 rfl
  have hBridge13 : q11EdgeS002G008082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G008082P03AtanIndex]
theorem q11EdgeS002G008082P03AtanRatio_exact : (q11EdgeS002G008082P03AtanReduced - (q11EdgeS002G008082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G008082P03AtanReduced * ((q11EdgeS002G008082P03AtanIndex : Rat) / 4)) = q11EdgeS002G008082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G008082P03AtanReduced = N3.frac (64867201237500000000) (740757190598367532373) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G008082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G008082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G008082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G008082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (740757190598367532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (740757190598367532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((64867201237500000000 : Int) * 1 - (0 : Int) * 740757190598367532373) * (740757190598367532373 : Int) = (64867201237500000000 : Int) * 740757190598367532373 * 1 := rfl
  have hBridge16 : (q11EdgeS002G008082P03AtanReduced - ((q11EdgeS002G008082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (64867201237500000000) (740757190598367532373) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (740757190598367532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64867201237500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 740757190598367532373 * 1 := rfl
  have hBridge22 : (q11EdgeS002G008082P03AtanReduced * ((q11EdgeS002G008082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G008082P03AtanReduced * ((q11EdgeS002G008082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (740757190598367532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (740757190598367532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (64867201237500000000 : Int) * 1 * (740757190598367532373 : Int) = (64867201237500000000 : Int) * 740757190598367532373 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082P03AtanReduced - ((q11EdgeS002G008082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082P03AtanReduced * ((q11EdgeS002G008082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (64867201237500000000) (740757190598367532373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G008082P03AtanRatio = N3.frac (64867201237500000000) (740757190598367532373) := rfl
  have hInt35 : (740757190598367532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (740757190598367532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (64867201237500000000 : Int) * 740757190598367532373 = (64867201237500000000 : Int) * 740757190598367532373 := rfl
  have hBridge38 : ((q11EdgeS002G008082P03AtanReduced - ((q11EdgeS002G008082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082P03AtanReduced * ((q11EdgeS002G008082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G008082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G008082P03AtanDown_exact : rdn q11EdgeS002G008082P03AtanRatio = q11EdgeS002G008082P03AtanDown := by
  have hBridge1 : q11EdgeS002G008082P03AtanRatio = N3.frac (64867201237500000000) (740757190598367532373) := rfl
  have hInt2 : 0 < (740757190598367532373 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (96282888545 : Int) * 740757190598367532373 ≤ (64867201237500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 627043594383761632715 rfl
  have hInt4 : (64867201237500000000 : Int) * 1099511627776 < ((96282888545 : Int)+1) * 740757190598367532373 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113713596214605899657 rfl
  have hBridge5 : (rdn q11EdgeS002G008082P03AtanRatio) = N3.frac (96282888545) 1099511627776 := root129_rdn_cert (96282888545 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082P03AtanDown = N3.frac (96282888545) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96282888545 : Int) * 1099511627776 = (96282888545 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G008082P03AtanRatio) = q11EdgeS002G008082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G008082P03AtanUp_exact : rup q11EdgeS002G008082P03AtanRatio = q11EdgeS002G008082P03AtanUp := by
  have hBridge1 : q11EdgeS002G008082P03AtanRatio = N3.frac (64867201237500000000) (740757190598367532373) := rfl
  have hInt2 : 0 < (740757190598367532373 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((96282888546 : Int)-1) * 740757190598367532373 < (64867201237500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627043594383761632714 rfl
  have hInt4 : (64867201237500000000 : Int) * 1099511627776 ≤ (96282888546 : Int) * 740757190598367532373 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113713596214605899658 rfl
  have hBridge5 : (rup q11EdgeS002G008082P03AtanRatio) = N3.frac (96282888546) 1099511627776 := root129_rup_cert (96282888546 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082P03AtanUp = N3.frac (48141444273) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96282888546 : Int) * 549755813888 = (48141444273 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G008082P03AtanRatio) = q11EdgeS002G008082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G008082P03AtanH0 : Rat := ((1784945963121221425398922437172145537084354304161243217835895406587087040290995976699860625145584344437471545612703128977793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G008082P03AtanH1 : Rat := ((491155185557773133595862330742203745580786472859582007287389655071328671124943001563964786563843391 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G008082P03AtanH2 : Rat := ((1217758159661401241376707542038683666432080308370112216803624005159473189893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G008082P03AtanH3 : Rat := ((143831120433901084279763585916014156692123224171199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G008082P03AtanH4 : Rat := ((13214750464121800891814711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G008082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082P03AtanP1 : Rat := ((9270394626568892217025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G008082P03AtanP2 : Rat := ((85940216532317390579287209769891619699850625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G008082P03AtanP3 : Rat := ((796699721547362213267245774248951517678150850627757437117581890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G008082P03AtanP4 : Rat := ((7385720817621599337242420180465003652946122326450552989302378630370672968614647312890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G008082P03AtanP5 : Rat := ((68468546581017279687761741034706831111683438006215067289928312233126998363386248256963015478500056517587890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G008082P03AtanP6 : Rat := ((634730446313644486491519806077955163240448036128058150832109645010757460803066717750982155129942474250336344106554157252949462890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G008082P03AtanH6_exact : hsum (-q11EdgeS002G008082P03AtanDown ^ 2) 6 0 = q11EdgeS002G008082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G008082P03AtanDown = N3.frac (96282888545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96282888545 : Int) * (96282888545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9270394626568892217025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P03AtanDown ^ 2) = (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) := pow_two q11EdgeS002G008082P03AtanDown
  have hBridge8 : (q11EdgeS002G008082P03AtanDown ^ 2) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P03AtanDown ^ 2)) = N3.frac (-9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G008082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G008082P03AtanH5_exact : hsum (-q11EdgeS002G008082P03AtanDown ^ 2) 5 1 = q11EdgeS002G008082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G008082P03AtanDown = N3.frac (96282888545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96282888545 : Int) * (96282888545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9270394626568892217025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P03AtanDown ^ 2) = (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) := pow_two q11EdgeS002G008082P03AtanDown
  have hBridge8 : (q11EdgeS002G008082P03AtanDown ^ 2) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P03AtanDown ^ 2)) = N3.frac (-9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9270394626568892217025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P03AtanDown ^ 2)) * q11EdgeS002G008082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082P03AtanDown ^ 2)) * q11EdgeS002G008082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082P03AtanDown ^ 2)) * q11EdgeS002G008082P03AtanH6)) = q11EdgeS002G008082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P03AtanDown ^ 2) 5 0 q11EdgeS002G008082P03AtanH6 q11EdgeS002G008082P03AtanH5 q11EdgeS002G008082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5550e308cbe36601 : q11EdgeS002G008082P03AtanH4 = N3.frac (13214750464121800891814711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P03AtanH4_exact : hsum (-q11EdgeS002G008082P03AtanDown ^ 2) 4 2 = q11EdgeS002G008082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G008082P03AtanDown = N3.frac (96282888545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96282888545 : Int) * (96282888545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9270394626568892217025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P03AtanDown ^ 2) = (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) := pow_two q11EdgeS002G008082P03AtanDown
  have hBridge8 : (q11EdgeS002G008082P03AtanDown ^ 2) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P03AtanDown ^ 2)) = N3.frac (-9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P03AtanH4 = N3.frac (13214750464121800891814711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5550e308cbe36601
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9270394626568892217025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9270394626568892217025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P03AtanDown ^ 2)) * q11EdgeS002G008082P03AtanH5) = N3.frac (-9270394626568892217025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9270394626568892217025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13214750464121800891814711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082P03AtanDown ^ 2)) * q11EdgeS002G008082P03AtanH5)) = N3.frac (13214750464121800891814711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13214750464121800891814711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13214750464121800891814711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082P03AtanDown ^ 2)) * q11EdgeS002G008082P03AtanH5)) = q11EdgeS002G008082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P03AtanDown ^ 2) 4 1 q11EdgeS002G008082P03AtanH5 q11EdgeS002G008082P03AtanH4 q11EdgeS002G008082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bdd60408774bff35 : q11EdgeS002G008082P03AtanH3 = N3.frac (143831120433901084279763585916014156692123224171199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P03AtanH3_exact : hsum (-q11EdgeS002G008082P03AtanDown ^ 2) 3 3 = q11EdgeS002G008082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G008082P03AtanDown = N3.frac (96282888545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96282888545 : Int) * (96282888545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9270394626568892217025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P03AtanDown ^ 2) = (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) := pow_two q11EdgeS002G008082P03AtanDown
  have hBridge8 : (q11EdgeS002G008082P03AtanDown ^ 2) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P03AtanDown ^ 2)) = N3.frac (-9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P03AtanH3 = N3.frac (143831120433901084279763585916014156692123224171199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bdd60408774bff35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P03AtanH4 = N3.frac (13214750464121800891814711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5550e308cbe36601
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9270394626568892217025 : Int) * (13214750464121800891814711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-122505951694043517485887503271123179116299654775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P03AtanDown ^ 2)) * q11EdgeS002G008082P03AtanH4) = N3.frac (-122505951694043517485887503271123179116299654775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-122505951694043517485887503271123179116299654775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143831120433901084279763585916014156692123224171199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082P03AtanDown ^ 2)) * q11EdgeS002G008082P03AtanH4)) = N3.frac (143831120433901084279763585916014156692123224171199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143831120433901084279763585916014156692123224171199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143831120433901084279763585916014156692123224171199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082P03AtanDown ^ 2)) * q11EdgeS002G008082P03AtanH4)) = q11EdgeS002G008082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P03AtanDown ^ 2) 3 2 q11EdgeS002G008082P03AtanH4 q11EdgeS002G008082P03AtanH3 q11EdgeS002G008082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ed26bc2119b64e9c : q11EdgeS002G008082P03AtanH2 = N3.frac (1217758159661401241376707542038683666432080308370112216803624005159473189893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P03AtanH2_exact : hsum (-q11EdgeS002G008082P03AtanDown ^ 2) 2 4 = q11EdgeS002G008082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G008082P03AtanDown = N3.frac (96282888545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96282888545 : Int) * (96282888545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9270394626568892217025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P03AtanDown ^ 2) = (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) := pow_two q11EdgeS002G008082P03AtanDown
  have hBridge8 : (q11EdgeS002G008082P03AtanDown ^ 2) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P03AtanDown ^ 2)) = N3.frac (-9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P03AtanH2 = N3.frac (1217758159661401241376707542038683666432080308370112216803624005159473189893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ed26bc2119b64e9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P03AtanH3 = N3.frac (143831120433901084279763585916014156692123224171199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bdd60408774bff35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9270394626568892217025 : Int) * (143831120433901084279763585916014156692123224171199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1333371246003819804903525195231773007273206432938344234929818467262462975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P03AtanDown ^ 2)) * q11EdgeS002G008082P03AtanH3) = N3.frac (-1333371246003819804903525195231773007273206432938344234929818467262462975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1333371246003819804903525195231773007273206432938344234929818467262462975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217758159661401241376707542038683666432080308370112216803624005159473189893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082P03AtanDown ^ 2)) * q11EdgeS002G008082P03AtanH3)) = N3.frac (1217758159661401241376707542038683666432080308370112216803624005159473189893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217758159661401241376707542038683666432080308370112216803624005159473189893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217758159661401241376707542038683666432080308370112216803624005159473189893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082P03AtanDown ^ 2)) * q11EdgeS002G008082P03AtanH3)) = q11EdgeS002G008082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P03AtanDown ^ 2) 2 3 q11EdgeS002G008082P03AtanH3 q11EdgeS002G008082P03AtanH2 q11EdgeS002G008082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_91374961b8549cf9 : q11EdgeS002G008082P03AtanH1 = N3.frac (491155185557773133595862330742203745580786472859582007287389655071328671124943001563964786563843391) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P03AtanH1_exact : hsum (-q11EdgeS002G008082P03AtanDown ^ 2) 1 5 = q11EdgeS002G008082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G008082P03AtanDown = N3.frac (96282888545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96282888545 : Int) * (96282888545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9270394626568892217025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P03AtanDown ^ 2) = (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) := pow_two q11EdgeS002G008082P03AtanDown
  have hBridge8 : (q11EdgeS002G008082P03AtanDown ^ 2) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P03AtanDown ^ 2)) = N3.frac (-9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P03AtanH1 = N3.frac (491155185557773133595862330742203745580786472859582007287389655071328671124943001563964786563843391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_91374961b8549cf9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P03AtanH2 = N3.frac (1217758159661401241376707542038683666432080308370112216803624005159473189893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ed26bc2119b64e9c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9270394626568892217025 : Int) * (1217758159661401241376707542038683666432080308370112216803624005159473189893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2257819739957095437387683382962792892438271804804782570376956335604085530384965491339455518505665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P03AtanDown ^ 2)) * q11EdgeS002G008082P03AtanH2) = N3.frac (-2257819739957095437387683382962792892438271804804782570376956335604085530384965491339455518505665) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2257819739957095437387683382962792892438271804804782570376956335604085530384965491339455518505665 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491155185557773133595862330742203745580786472859582007287389655071328671124943001563964786563843391 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082P03AtanDown ^ 2)) * q11EdgeS002G008082P03AtanH2)) = N3.frac (491155185557773133595862330742203745580786472859582007287389655071328671124943001563964786563843391) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491155185557773133595862330742203745580786472859582007287389655071328671124943001563964786563843391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491155185557773133595862330742203745580786472859582007287389655071328671124943001563964786563843391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082P03AtanDown ^ 2)) * q11EdgeS002G008082P03AtanH2)) = q11EdgeS002G008082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P03AtanDown ^ 2) 1 4 q11EdgeS002G008082P03AtanH2 q11EdgeS002G008082P03AtanH1 q11EdgeS002G008082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d0d2be49694ecd32 : q11EdgeS002G008082P03AtanH0 = N3.frac (1784945963121221425398922437172145537084354304161243217835895406587087040290995976699860625145584344437471545612703128977793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P03AtanH0_exact : hsum (-q11EdgeS002G008082P03AtanDown ^ 2) 0 6 = q11EdgeS002G008082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G008082P03AtanDown = N3.frac (96282888545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96282888545 : Int) * (96282888545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9270394626568892217025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P03AtanDown ^ 2) = (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) := pow_two q11EdgeS002G008082P03AtanDown
  have hBridge8 : (q11EdgeS002G008082P03AtanDown ^ 2) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P03AtanDown ^ 2)) = N3.frac (-9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P03AtanH0 = N3.frac (1784945963121221425398922437172145537084354304161243217835895406587087040290995976699860625145584344437471545612703128977793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d0d2be49694ecd32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P03AtanH1 = N3.frac (491155185557773133595862330742203745580786472859582007287389655071328671124943001563964786563843391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_91374961b8549cf9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9270394626568892217025 : Int) * (491155185557773133595862330742203745580786472859582007287389655071328671124943001563964786563843391 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-4553202393006227232629549025941691826131810269408676555751527495581761766674971178483604677551172747609352564410883931775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P03AtanDown ^ 2)) * q11EdgeS002G008082P03AtanH1) = N3.frac (-4553202393006227232629549025941691826131810269408676555751527495581761766674971178483604677551172747609352564410883931775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-4553202393006227232629549025941691826131810269408676555751527495581761766674971178483604677551172747609352564410883931775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1784945963121221425398922437172145537084354304161243217835895406587087040290995976699860625145584344437471545612703128977793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082P03AtanDown ^ 2)) * q11EdgeS002G008082P03AtanH1)) = N3.frac (1784945963121221425398922437172145537084354304161243217835895406587087040290995976699860625145584344437471545612703128977793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1784945963121221425398922437172145537084354304161243217835895406587087040290995976699860625145584344437471545612703128977793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1784945963121221425398922437172145537084354304161243217835895406587087040290995976699860625145584344437471545612703128977793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082P03AtanDown ^ 2)) * q11EdgeS002G008082P03AtanH1)) = q11EdgeS002G008082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P03AtanDown ^ 2) 0 5 q11EdgeS002G008082P03AtanH1 q11EdgeS002G008082P03AtanH0 q11EdgeS002G008082P03AtanH1_exact hBridge33
theorem q11EdgeS002G008082P03AtanP0_exact : (q11EdgeS002G008082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G008082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G008082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3fc308e04581b661 : q11EdgeS002G008082P03AtanP1 = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P03AtanP1_exact : (q11EdgeS002G008082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G008082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G008082P03AtanP1 = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3fc308e04581b661
  have hBridge2 : q11EdgeS002G008082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082P03AtanDown = N3.frac (96282888545) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96282888545 : Int) * (96282888545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9270394626568892217025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P03AtanDown ^ 2) = (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) := pow_two q11EdgeS002G008082P03AtanDown
  have hBridge10 : (q11EdgeS002G008082P03AtanDown ^ 2) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9270394626568892217025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9270394626568892217025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P03AtanP0 * (q11EdgeS002G008082P03AtanDown ^ 2)) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9270394626568892217025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9270394626568892217025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P03AtanP0 * (q11EdgeS002G008082P03AtanDown ^ 2)) = q11EdgeS002G008082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P03AtanDown ^ 2) 0 q11EdgeS002G008082P03AtanP0 q11EdgeS002G008082P03AtanP1 q11EdgeS002G008082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dfe5afd4f6e22314 : q11EdgeS002G008082P03AtanP2 = N3.frac (85940216532317390579287209769891619699850625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P03AtanP2_exact : (q11EdgeS002G008082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G008082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G008082P03AtanP2 = N3.frac (85940216532317390579287209769891619699850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfe5afd4f6e22314
  have hBridge2 : q11EdgeS002G008082P03AtanP1 = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3fc308e04581b661
  have hBridge3 : q11EdgeS002G008082P03AtanDown = N3.frac (96282888545) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96282888545 : Int) * (96282888545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9270394626568892217025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P03AtanDown ^ 2) = (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) := pow_two q11EdgeS002G008082P03AtanDown
  have hBridge10 : (q11EdgeS002G008082P03AtanDown ^ 2) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9270394626568892217025 : Int) * (9270394626568892217025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (85940216532317390579287209769891619699850625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P03AtanP1 * (q11EdgeS002G008082P03AtanDown ^ 2)) = N3.frac (85940216532317390579287209769891619699850625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85940216532317390579287209769891619699850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (85940216532317390579287209769891619699850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P03AtanP1 * (q11EdgeS002G008082P03AtanDown ^ 2)) = q11EdgeS002G008082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P03AtanDown ^ 2) 1 q11EdgeS002G008082P03AtanP1 q11EdgeS002G008082P03AtanP2 q11EdgeS002G008082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_281a647a2a550571 : q11EdgeS002G008082P03AtanP3 = N3.frac (796699721547362213267245774248951517678150850627757437117581890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P03AtanP3_exact : (q11EdgeS002G008082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G008082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G008082P03AtanP3 = N3.frac (796699721547362213267245774248951517678150850627757437117581890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_281a647a2a550571
  have hBridge2 : q11EdgeS002G008082P03AtanP2 = N3.frac (85940216532317390579287209769891619699850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfe5afd4f6e22314
  have hBridge3 : q11EdgeS002G008082P03AtanDown = N3.frac (96282888545) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96282888545 : Int) * (96282888545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9270394626568892217025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P03AtanDown ^ 2) = (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) := pow_two q11EdgeS002G008082P03AtanDown
  have hBridge10 : (q11EdgeS002G008082P03AtanDown ^ 2) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85940216532317390579287209769891619699850625 : Int) * (9270394626568892217025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (796699721547362213267245774248951517678150850627757437117581890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P03AtanP2 * (q11EdgeS002G008082P03AtanDown ^ 2)) = N3.frac (796699721547362213267245774248951517678150850627757437117581890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (796699721547362213267245774248951517678150850627757437117581890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (796699721547362213267245774248951517678150850627757437117581890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P03AtanP2 * (q11EdgeS002G008082P03AtanDown ^ 2)) = q11EdgeS002G008082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P03AtanDown ^ 2) 2 q11EdgeS002G008082P03AtanP2 q11EdgeS002G008082P03AtanP3 q11EdgeS002G008082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f98b19cc1789c648 : q11EdgeS002G008082P03AtanP4 = N3.frac (7385720817621599337242420180465003652946122326450552989302378630370672968614647312890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P03AtanP4_exact : (q11EdgeS002G008082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G008082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G008082P03AtanP4 = N3.frac (7385720817621599337242420180465003652946122326450552989302378630370672968614647312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f98b19cc1789c648
  have hBridge2 : q11EdgeS002G008082P03AtanP3 = N3.frac (796699721547362213267245774248951517678150850627757437117581890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_281a647a2a550571
  have hBridge3 : q11EdgeS002G008082P03AtanDown = N3.frac (96282888545) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96282888545 : Int) * (96282888545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9270394626568892217025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P03AtanDown ^ 2) = (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) := pow_two q11EdgeS002G008082P03AtanDown
  have hBridge10 : (q11EdgeS002G008082P03AtanDown ^ 2) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (796699721547362213267245774248951517678150850627757437117581890625 : Int) * (9270394626568892217025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7385720817621599337242420180465003652946122326450552989302378630370672968614647312890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P03AtanP3 * (q11EdgeS002G008082P03AtanDown ^ 2)) = N3.frac (7385720817621599337242420180465003652946122326450552989302378630370672968614647312890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7385720817621599337242420180465003652946122326450552989302378630370672968614647312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7385720817621599337242420180465003652946122326450552989302378630370672968614647312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P03AtanP3 * (q11EdgeS002G008082P03AtanDown ^ 2)) = q11EdgeS002G008082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P03AtanDown ^ 2) 3 q11EdgeS002G008082P03AtanP3 q11EdgeS002G008082P03AtanP4 q11EdgeS002G008082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ceb3cd53bf24d630 : q11EdgeS002G008082P03AtanP5 = N3.frac (68468546581017279687761741034706831111683438006215067289928312233126998363386248256963015478500056517587890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P03AtanP5_exact : (q11EdgeS002G008082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G008082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G008082P03AtanP5 = N3.frac (68468546581017279687761741034706831111683438006215067289928312233126998363386248256963015478500056517587890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ceb3cd53bf24d630
  have hBridge2 : q11EdgeS002G008082P03AtanP4 = N3.frac (7385720817621599337242420180465003652946122326450552989302378630370672968614647312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f98b19cc1789c648
  have hBridge3 : q11EdgeS002G008082P03AtanDown = N3.frac (96282888545) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96282888545 : Int) * (96282888545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9270394626568892217025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P03AtanDown ^ 2) = (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) := pow_two q11EdgeS002G008082P03AtanDown
  have hBridge10 : (q11EdgeS002G008082P03AtanDown ^ 2) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7385720817621599337242420180465003652946122326450552989302378630370672968614647312890625 : Int) * (9270394626568892217025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (68468546581017279687761741034706831111683438006215067289928312233126998363386248256963015478500056517587890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P03AtanP4 * (q11EdgeS002G008082P03AtanDown ^ 2)) = N3.frac (68468546581017279687761741034706831111683438006215067289928312233126998363386248256963015478500056517587890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68468546581017279687761741034706831111683438006215067289928312233126998363386248256963015478500056517587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (68468546581017279687761741034706831111683438006215067289928312233126998363386248256963015478500056517587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P03AtanP4 * (q11EdgeS002G008082P03AtanDown ^ 2)) = q11EdgeS002G008082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P03AtanDown ^ 2) 4 q11EdgeS002G008082P03AtanP4 q11EdgeS002G008082P03AtanP5 q11EdgeS002G008082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a3ff192111c01bbe : q11EdgeS002G008082P03AtanP6 = N3.frac (634730446313644486491519806077955163240448036128058150832109645010757460803066717750982155129942474250336344106554157252949462890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G008082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P03AtanP6_exact : (q11EdgeS002G008082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G008082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G008082P03AtanP6 = N3.frac (634730446313644486491519806077955163240448036128058150832109645010757460803066717750982155129942474250336344106554157252949462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a3ff192111c01bbe
  have hBridge2 : q11EdgeS002G008082P03AtanP5 = N3.frac (68468546581017279687761741034706831111683438006215067289928312233126998363386248256963015478500056517587890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ceb3cd53bf24d630
  have hBridge3 : q11EdgeS002G008082P03AtanDown = N3.frac (96282888545) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96282888545 : Int) * (96282888545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9270394626568892217025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P03AtanDown ^ 2) = (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanDown) := pow_two q11EdgeS002G008082P03AtanDown
  have hBridge10 : (q11EdgeS002G008082P03AtanDown ^ 2) = N3.frac (9270394626568892217025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68468546581017279687761741034706831111683438006215067289928312233126998363386248256963015478500056517587890625 : Int) * (9270394626568892217025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (634730446313644486491519806077955163240448036128058150832109645010757460803066717750982155129942474250336344106554157252949462890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P03AtanP5 * (q11EdgeS002G008082P03AtanDown ^ 2)) = N3.frac (634730446313644486491519806077955163240448036128058150832109645010757460803066717750982155129942474250336344106554157252949462890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (634730446313644486491519806077955163240448036128058150832109645010757460803066717750982155129942474250336344106554157252949462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (634730446313644486491519806077955163240448036128058150832109645010757460803066717750982155129942474250336344106554157252949462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P03AtanP5 * (q11EdgeS002G008082P03AtanDown ^ 2)) = q11EdgeS002G008082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P03AtanDown ^ 2) 5 q11EdgeS002G008082P03AtanP5 q11EdgeS002G008082P03AtanP6 q11EdgeS002G008082P03AtanP5_exact hBridge19
def q11EdgeS002G008082P03AtanSeries : QI := ⟨((2700954009358345319190472832592753110968988576269440913877676899841445587025291977684604607511283866890709619659244577804763157830707551954826719338014612978155 : Rat) / (9009 * 2 ^ 520)), ((2700954009386553855441884095752422905240967913103931443797213182330945143755930449002063273009213176241247249797042800867210556628808776668921537205653922579989 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G008082P03AtanShifted : QI := ⟨((2700954009358345319190472832592753110968988576269440913877676899841445587025291977684604607511283866890709619659244577804763157830707551954826719338014612978155 : Rat) / (9009 * 2 ^ 520)), ((2700954009386553855441884095752422905240967913103931443797213182330945143755930449002063273009213176241247249797042800867210556628808776668921537205653922579989 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G008082P03AtanPositive : QI := ⟨((4374691548837455196594694805918956108046103093290237064450289277993696905744249819867074957601690386076330187721062356165064855864620142619922347298320995784798496855364749307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4374691548840145372262078349740287270649258152874072781523299449792114679259352709364542481352568054245777893909702553277808572578660503293753895783348588225604189390019999749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G008082P03AtanValue : QI := ⟨((407767729963 : Rat) / 274877906944), ((815535459927 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_07a2902b004d70ef : q11EdgeS002G008082P03AtanSeries.lo = N3.frac (2700954009358345319190472832592753110968988576269440913877676899841445587025291977684604607511283866890709619659244577804763157830707551954826719338014612978155) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07efb896728eb790 : q11EdgeS002G008082P03AtanSeries.hi = N3.frac (2700954009386553855441884095752422905240967913103931443797213182330945143755930449002063273009213176241247249797042800867210556628808776668921537205653922579989) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P03AtanSeries_exact : atser q11EdgeS002G008082P03AtanRatio = q11EdgeS002G008082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G008082P03AtanRatio q11EdgeS002G008082P03AtanDown q11EdgeS002G008082P03AtanUp q11EdgeS002G008082P03AtanH0 q11EdgeS002G008082P03AtanP6 q11EdgeS002G008082P03AtanSeries
    q11EdgeS002G008082P03AtanDown_exact q11EdgeS002G008082P03AtanUp_exact q11EdgeS002G008082P03AtanH0_exact q11EdgeS002G008082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P03AtanDown = N3.frac (96282888545) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G008082P03AtanUp = N3.frac (48141444273) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G008082P03AtanH0 = N3.frac (1784945963121221425398922437172145537084354304161243217835895406587087040290995976699860625145584344437471545612703128977793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d0d2be49694ecd32
  have hBridge7 : q11EdgeS002G008082P03AtanP6 = N3.frac (634730446313644486491519806077955163240448036128058150832109645010757460803066717750982155129942474250336344106554157252949462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a3ff192111c01bbe
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (96282888545 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96282888545 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G008082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (96282888545 : Int) * (1784945963121221425398922437172145537084354304161243217835895406587087040290995976699860625145584344437471545612703128977793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (171859753226048242825950481181345453725612049730848010451530673532701960336551889991636097487926321834369963547836779103541603199081185 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanH0) = N3.frac (171859753226048242825950481181345453725612049730848010451530673532701960336551889991636097487926321834369963547836779103541603199081185) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (96282888545 : Int) * (634730446313644486491519806077955163240448036128058150832109645010757460803066717750982155129942474250336344106554157252949462890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (61113680818534738205616759576263770563787339298381956283846811957790275924528878979416787906660151240506666648374121526792136508015660400390625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanP6) = N3.frac (61113680818534738205616759576263770563787339298381956283846811957790275924528878979416787906660151240506666648374121526792136508015660400390625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (61113680818534738205616759576263770563787339298381956283846811957790275924528878979416787906660151240506666648374121526792136508015660400390625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (61113680818534738205616759576263770563787339298381956283846811957790275924528878979416787906660151240506666648374121526792136508015660400390625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanP6) / (13 : Rat)) = N3.frac (61113680818534738205616759576263770563787339298381956283846811957790275924528878979416787906660151240506666648374121526792136508015660400390625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((171859753226048242825950481181345453725612049730848010451530673532701960336551889991636097487926321834369963547836779103541603199081185 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (61113680818534738205616759576263770563787339298381956283846811957790275924528878979416787906660151240506666648374121526792136508015660400390625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2700954009358345319190472832592753110968988576269440913877676899841445587025291977684604607511283866890709619659244577804763157830707551954826719338014612978155 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanH0) - ((q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanP6) / (13 : Rat))) = N3.frac (2700954009358345319190472832592753110968988576269440913877676899841445587025291977684604607511283866890709619659244577804763157830707551954826719338014612978155) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((171859753226048242825950481181345453725612049730848010451530673532701960336551889991636097487926321834369963547836779103541603199081185 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (61113680818534738205616759576263770563787339298381956283846811957790275924528878979416787906660151240506666648374121526792136508015660400390625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2700954009358430022752087321739906095797761277855442323129944457232854998706665475007036004537549338558748250628863920044737804363143685856026829043329554384405 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanH0) + ((q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanP6) / (13 : Rat))) = N3.frac (2700954009358430022752087321739906095797761277855442323129944457232854998706665475007036004537549338558748250628863920044737804363143685856026829043329554384405) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((48141444273 : Int) * 1099511627776 - (96282888545 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G008082P03AtanUp - q11EdgeS002G008082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2700954009358430022752087321739906095797761277855442323129944457232854998706665475007036004537549338558748250628863920044737804363143685856026829043329554384405 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2700954009386553855441884095752422905240967913103931443797213182330945143755930449002063273009213176241247249797042800867210556628808776668921537205653922579989 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanH0) + ((q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G008082P03AtanUp - q11EdgeS002G008082P03AtanDown)) = N3.frac (2700954009386553855441884095752422905240967913103931443797213182330945143755930449002063273009213176241247249797042800867210556628808776668921537205653922579989) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G008082P03AtanSeries.lo = N3.frac (2700954009358345319190472832592753110968988576269440913877676899841445587025291977684604607511283866890709619659244577804763157830707551954826719338014612978155) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07a2902b004d70ef
  have hBridge52 : q11EdgeS002G008082P03AtanSeries.hi = N3.frac (2700954009386553855441884095752422905240967913103931443797213182330945143755930449002063273009213176241247249797042800867210556628808776668921537205653922579989) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07efb896728eb790
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2700954009358345319190472832592753110968988576269440913877676899841445587025291977684604607511283866890709619659244577804763157830707551954826719338014612978155 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2700954009358345319190472832592753110968988576269440913877676899841445587025291977684604607511283866890709619659244577804763157830707551954826719338014612978155 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanH0) - ((q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanP6) / (13 : Rat))) = q11EdgeS002G008082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2700954009386553855441884095752422905240967913103931443797213182330945143755930449002063273009213176241247249797042800867210556628808776668921537205653922579989 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2700954009386553855441884095752422905240967913103931443797213182330945143755930449002063273009213176241247249797042800867210556628808776668921537205653922579989 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanH0) + ((q11EdgeS002G008082P03AtanDown * q11EdgeS002G008082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G008082P03AtanUp - q11EdgeS002G008082P03AtanDown)) = q11EdgeS002G008082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d72d26b0ff28e189 : q11EdgeS002G008082P03AtanShifted.lo = N3.frac (2700954009358345319190472832592753110968988576269440913877676899841445587025291977684604607511283866890709619659244577804763157830707551954826719338014612978155) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_639b3a85afdd30c7 : q11EdgeS002G008082P03AtanShifted.hi = N3.frac (2700954009386553855441884095752422905240967913103931443797213182330945143755930449002063273009213176241247249797042800867210556628808776668921537205653922579989) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P03AtanShifted_exact : atanS q11EdgeS002G008082P03AtanReduced = q11EdgeS002G008082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G008082P03AtanReduced q11EdgeS002G008082P03AtanRatio q11EdgeS002G008082P03AtanIndex q11EdgeS002G008082P03AtanSeries q11EdgeS002G008082P03AtanShifted
    q11EdgeS002G008082P03AtanIndex_exact q11EdgeS002G008082P03AtanRatio_exact q11EdgeS002G008082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P03AtanSeries.lo = N3.frac (2700954009358345319190472832592753110968988576269440913877676899841445587025291977684604607511283866890709619659244577804763157830707551954826719338014612978155) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07a2902b004d70ef
  have hBridge5 : q11EdgeS002G008082P03AtanSeries.hi = N3.frac (2700954009386553855441884095752422905240967913103931443797213182330945143755930449002063273009213176241247249797042800867210556628808776668921537205653922579989) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07efb896728eb790
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2700954009358345319190472832592753110968988576269440913877676899841445587025291977684604607511283866890709619659244577804763157830707551954826719338014612978155 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2700954009358345319190472832592753110968988576269440913877676899841445587025291977684604607511283866890709619659244577804763157830707551954826719338014612978155 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G008082P03AtanSeries.lo) = N3.frac (2700954009358345319190472832592753110968988576269440913877676899841445587025291977684604607511283866890709619659244577804763157830707551954826719338014612978155) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2700954009386553855441884095752422905240967913103931443797213182330945143755930449002063273009213176241247249797042800867210556628808776668921537205653922579989 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2700954009386553855441884095752422905240967913103931443797213182330945143755930449002063273009213176241247249797042800867210556628808776668921537205653922579989 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G008082P03AtanSeries.hi) = N3.frac (2700954009386553855441884095752422905240967913103931443797213182330945143755930449002063273009213176241247249797042800867210556628808776668921537205653922579989) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G008082P03AtanShifted.lo = N3.frac (2700954009358345319190472832592753110968988576269440913877676899841445587025291977684604607511283866890709619659244577804763157830707551954826719338014612978155) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d72d26b0ff28e189
  have hBridge17 : q11EdgeS002G008082P03AtanShifted.hi = N3.frac (2700954009386553855441884095752422905240967913103931443797213182330945143755930449002063273009213176241247249797042800867210556628808776668921537205653922579989) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_639b3a85afdd30c7
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2700954009358345319190472832592753110968988576269440913877676899841445587025291977684604607511283866890709619659244577804763157830707551954826719338014612978155 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2700954009358345319190472832592753110968988576269440913877676899841445587025291977684604607511283866890709619659244577804763157830707551954826719338014612978155 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G008082P03AtanSeries.lo) = q11EdgeS002G008082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2700954009386553855441884095752422905240967913103931443797213182330945143755930449002063273009213176241247249797042800867210556628808776668921537205653922579989 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2700954009386553855441884095752422905240967913103931443797213182330945143755930449002063273009213176241247249797042800867210556628808776668921537205653922579989 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G008082P03AtanSeries.hi) = q11EdgeS002G008082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G008082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8cae53467b09231a : q11EdgeS002G008082P03AtanPositive.lo = N3.frac (4374691548837455196594694805918956108046103093290237064450289277993696905744249819867074957601690386076330187721062356165064855864620142619922347298320995784798496855364749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86ae69615a7f7f40 : q11EdgeS002G008082P03AtanPositive.hi = N3.frac (4374691548840145372262078349740287270649258152874072781523299449792114679259352709364542481352568054245777893909702553277808572578660503293753895783348588225604189390019999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P03AtanPositive_exact : atanP q11EdgeS002G008082P03AtanMagnitude = q11EdgeS002G008082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G008082P03AtanMagnitude q11EdgeS002G008082P03AtanReduced q11EdgeS002G008082P03AtanShifted q11EdgeS002G008082P03AtanPositive
    q11EdgeS002G008082P03AtanReduced_exact q11EdgeS002G008082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P03AtanMagnitude = N3.frac (740757190598367532373) (64867201237500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64867201237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64867201237499999999 rfl
  have hInt7 : (1 : Int) * 64867201237500000000 < (740757190598367532373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 675889989360867532372 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G008082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G008082P03AtanShifted.lo = N3.frac (2700954009358345319190472832592753110968988576269440913877676899841445587025291977684604607511283866890709619659244577804763157830707551954826719338014612978155) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d72d26b0ff28e189
  have hBridge24 : q11EdgeS002G008082P03AtanShifted.hi = N3.frac (2700954009386553855441884095752422905240967913103931443797213182330945143755930449002063273009213176241247249797042800867210556628808776668921537205653922579989) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_639b3a85afdd30c7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2700954009386553855441884095752422905240967913103931443797213182330945143755930449002063273009213176241247249797042800867210556628808776668921537205653922579989 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4374691548837455196594694805918956108046103093290237064450289277993696905744249819867074957601690386076330187721062356165064855864620142619922347298320995784798496855364749307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082P03AtanShifted.hi) = N3.frac (4374691548837455196594694805918956108046103093290237064450289277993696905744249819867074957601690386076330187721062356165064855864620142619922347298320995784798496855364749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2700954009358345319190472832592753110968988576269440913877676899841445587025291977684604607511283866890709619659244577804763157830707551954826719338014612978155 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4374691548840145372262078349740287270649258152874072781523299449792114679259352709364542481352568054245777893909702553277808572578660503293753895783348588225604189390019999749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082P03AtanShifted.lo) = N3.frac (4374691548840145372262078349740287270649258152874072781523299449792114679259352709364542481352568054245777893909702553277808572578660503293753895783348588225604189390019999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G008082P03AtanPositive.lo = N3.frac (4374691548837455196594694805918956108046103093290237064450289277993696905744249819867074957601690386076330187721062356165064855864620142619922347298320995784798496855364749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cae53467b09231a
  have hBridge46 : q11EdgeS002G008082P03AtanPositive.hi = N3.frac (4374691548840145372262078349740287270649258152874072781523299449792114679259352709364542481352568054245777893909702553277808572578660503293753895783348588225604189390019999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86ae69615a7f7f40
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4374691548837455196594694805918956108046103093290237064450289277993696905744249819867074957601690386076330187721062356165064855864620142619922347298320995784798496855364749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4374691548837455196594694805918956108046103093290237064450289277993696905744249819867074957601690386076330187721062356165064855864620142619922347298320995784798496855364749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082P03AtanShifted.hi) = q11EdgeS002G008082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4374691548840145372262078349740287270649258152874072781523299449792114679259352709364542481352568054245777893909702553277808572578660503293753895783348588225604189390019999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4374691548840145372262078349740287270649258152874072781523299449792114679259352709364542481352568054245777893909702553277808572578660503293753895783348588225604189390019999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082P03AtanShifted.lo) = q11EdgeS002G008082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G008082P03AtanValue_exact : atanI q11EdgeS002G008082P03AtanArgument = q11EdgeS002G008082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G008082P03AtanArgument q11EdgeS002G008082P03AtanMagnitude q11EdgeS002G008082P03AtanPositive q11EdgeS002G008082P03AtanValue
    q11EdgeS002G008082P03AtanMagnitude_exact q11EdgeS002G008082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P03AtanArgument = N3.frac (740757190598367532373) (64867201237500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64867201237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64867201237499999999 rfl
  have hInt7 : (0 : Int) * 64867201237500000000 ≤ (740757190598367532373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 740757190598367532373 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G008082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082P03AtanPositive.lo = N3.frac (4374691548837455196594694805918956108046103093290237064450289277993696905744249819867074957601690386076330187721062356165064855864620142619922347298320995784798496855364749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cae53467b09231a
  have hBridge10 : q11EdgeS002G008082P03AtanPositive.hi = N3.frac (4374691548840145372262078349740287270649258152874072781523299449792114679259352709364542481352568054245777893909702553277808572578660503293753895783348588225604189390019999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86ae69615a7f7f40
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1631070919852 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4374691548837455196594694805918956108046103093290237064450289277993696905744249819867074957601690386076330187721062356165064855864620142619922347298320995784798496855364749307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2858694864464843161679344932488146481044544733006107581555647533320915519504224795066471535642415035317481438384091486246743995347337398548068085461489956800112748749737951232 rfl
  have hInt13 : (4374691548837455196594694805918956108046103093290237064450289277993696905744249819867074957601690386076330187721062356165064855864620142619922347298320995784798496855364749307 : Int) * 1099511627776 < ((1631070919852 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 90302734188791049015537665383837595187428086274089487289849660196891417676746511427866490533992019859752375346427381725459831074850752053675585043778881599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G008082P03AtanPositive.lo) = N3.frac (1631070919852) 1099511627776 := root129_rdn_cert (1631070919852 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1631070919854 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4374691548840145372262078349740287270649258152874072781523299449792114679259352709364542481352568054245777893909702553277808572578660503293753895783348588225604189390019999749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2867576692859476368891716239565719481166050330439518742993885838683587933804825157595579547102637602521419672071911976045275047171811329541679343820801042105878453218101428223 rfl
  have hInt17 : (4374691548840145372262078349740287270649258152874072781523299449792114679259352709364542481352568054245777893909702553277808572578660503293753895783348588225604189390019999749 : Int) * 1099511627776 ≤ (1631070919854 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 81420905794157841803166358306264595065922488840678325851611354834219003376146148898758479073769452655814141658606891926928779250376821060064326684467796294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G008082P03AtanPositive.hi) = N3.frac (1631070919854) 1099511627776 := root129_rup_cert (1631070919854 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G008082P03AtanValue.lo = N3.frac (407767729963) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G008082P03AtanValue.hi = N3.frac (815535459927) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1631070919852 : Int) * 274877906944 = (407767729963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G008082P03AtanPositive.lo) = q11EdgeS002G008082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1631070919854 : Int) * 549755813888 = (815535459927 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G008082P03AtanPositive.hi) = q11EdgeS002G008082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G008082P03 : EV := ⟨⟨((-574968045835 : Rat) / 1099511627776), ((-574968045827 : Rat) / 1099511627776)⟩, ⟨((631773683323 : Rat) / 1099511627776), ((1263547366653 : Rat) / 2199023255552)⟩, ⟨((407767729963 : Rat) / 274877906944), ((815535459927 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G008082P03AtU_exact : edge q11EdgeS002G008082P03U q11EdgeS002G008082Y = q11EdgeS002G008082P03 := by
  refine q11Edge082_exact q11EdgeS002G008082P03U q11EdgeS002G008082Y q11EdgeS002G008082P03LogArgument q11EdgeS002G008082P03AtanArgument q11EdgeS002G008082P03LogValue q11EdgeS002G008082P03AtanValue q11EdgeS002G008082P03
    q11EdgeS002G008082P03LogArgument_exact q11EdgeS002G008082P03AtanArgument_exact q11EdgeS002G008082P03LogValue_exact q11EdgeS002G008082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P03U = N3.frac (2222271571795102597119) (1255777126167308311250) := rfl
  have hBridge5 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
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
  have hInt17 : 0 < (1255777126167308311250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255777126167308311249 rfl
  have hInt18 : (0 : Int) * 1255777126167308311250 ≤ (2222271571795102597119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2222271571795102597119 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G008082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1004621700933846649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004621700933846648 rfl
  have hInt22 : (0 : Int) * 1004621700933846649 ≤ (155681282970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155681282970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G008082P03LogValue.lo = N3.frac (631773683323) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G008082P03LogValue.hi = N3.frac (1263547366653) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (631773683323 : Int) * (1099511627776 : Int) = (631773683323 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P03LogValue.lo) = N3.frac (631773683323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1263547366653 : Int) * (2199023255552 : Int) = (1263547366653 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P03LogValue.hi) = N3.frac (1263547366653) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G008082P03AtanValue.lo = N3.frac (407767729963) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G008082P03AtanValue.hi = N3.frac (815535459927) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((631773683323 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-467737944453 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P03LogValue.lo) - (1 : Rat)) = N3.frac (-467737944453) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255777126167308311250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1380741552116084485418941153280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2222271571795102597119 : Int) * (-467737944453 : Int) * (1380741552116084485418941153280000 : Int) = (-1039440737007778700068682859830907 : Int) * 1255777126167308311250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1039440737007778700068682859830907) (1380741552116084485418941153280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2157408675181382008467095552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (155681282970000000 : Int) * (407767729963 : Int) * (2157408675181382008467095552 : Int) = (495951588706283989297734375 : Int) * 1004621700933846649 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G008082Y * q11EdgeS002G008082P03AtanValue.lo) = N3.frac (495951588706283989297734375) (2157408675181382008467095552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1380741552116084485418941153280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2157408675181382008467095552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1380741552116084485418941153280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1039440737007778700068682859830907 : Int) * 2157408675181382008467095552 + (495951588706283989297734375 : Int) * 1380741552116084485418941153280000) * (1380741552116084485418941153280000 : Int) = (-722031720235756946918132859830907 : Int) * 1380741552116084485418941153280000 * 2157408675181382008467095552 := rfl
  have hBridge57 : ((q11EdgeS002G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P03AtanValue.lo)) = N3.frac (-722031720235756946918132859830907) (1380741552116084485418941153280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1263547366653 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-935475888899 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P03LogValue.hi) - (1 : Rat)) = N3.frac (-935475888899) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255777126167308311250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2761483104232168970837882306560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2222271571795102597119 : Int) * (-935475888899 : Int) * (2761483104232168970837882306560000 : Int) = (-2078881474000001499134800001481981 : Int) * 1255777126167308311250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2078881474000001499134800001481981) (2761483104232168970837882306560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4314817350362764016934191104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (155681282970000000 : Int) * (815535459927 : Int) * (4314817350362764016934191104 : Int) = (991903177413784238618671875 : Int) * 1004621700933846649 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G008082Y * q11EdgeS002G008082P03AtanValue.hi) = N3.frac (991903177413784238618671875) (4314817350362764016934191104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2761483104232168970837882306560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4314817350362764016934191104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2761483104232168970837882306560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2078881474000001499134800001481981 : Int) * 4314817350362764016934191104 + (991903177413784238618671875 : Int) * 2761483104232168970837882306560000) * (2761483104232168970837882306560000 : Int) = (-1444063440455179586418850001481981 : Int) * 2761483104232168970837882306560000 * 4314817350362764016934191104 := rfl
  have hBridge77 : ((q11EdgeS002G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P03AtanValue.hi)) = N3.frac (-1444063440455179586418850001481981) (2761483104232168970837882306560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1380741552116084485418941153280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-574968045835 : Int) * 1380741552116084485418941153280000 ≤ (-722031720235756946918132859830907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1047346467633858872948200904327168 rfl
  have hInt80 : (-722031720235756946918132859830907 : Int) * 1099511627776 < ((-574968045835 : Int)+1) * 1380741552116084485418941153280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333395084482225612470740248952831 rfl
  have hBridge81 : (rdn ((q11EdgeS002G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P03AtanValue.lo))) = N3.frac (-574968045835) 1099511627776 := root129_rdn_cert (-574968045835 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2761483104232168970837882306560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-574968045827 : Int)-1) * 2761483104232168970837882306560000 < (-1444063440455179586418850001481981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 724072142758881937227483388575743 rfl
  have hInt84 : (-1444063440455179586418850001481981 : Int) * 1099511627776 ≤ (-574968045827 : Int) * 2761483104232168970837882306560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2037410961473287033610398917984256 rfl
  have hBridge85 : (rup ((q11EdgeS002G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P03AtanValue.hi))) = N3.frac (-574968045827) 1099511627776 := root129_rup_cert (-574968045827 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G008082P03.g.lo = N3.frac (-574968045835) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-574968045835 : Int) * 1099511627776 = (-574968045835 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P03AtanValue.lo))) = q11EdgeS002G008082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G008082P03.g.hi = N3.frac (-574968045827) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-574968045827 : Int) * 1099511627776 = (-574968045827 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P03AtanValue.hi))) = q11EdgeS002G008082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G008082P03.l.lo = N3.frac (631773683323) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (631773683323 : Int) * 1099511627776 = (631773683323 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P03LogValue.lo) = q11EdgeS002G008082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G008082P03.l.hi = N3.frac (1263547366653) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1263547366653 : Int) * 2199023255552 = (1263547366653 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P03LogValue.hi) = q11EdgeS002G008082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G008082P03.a.lo = N3.frac (407767729963) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (407767729963 : Int) * 274877906944 = (407767729963 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G008082P03AtanValue.lo = q11EdgeS002G008082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G008082P03.a.hi = N3.frac (815535459927) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (815535459927 : Int) * 549755813888 = (815535459927 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G008082P03AtanValue.hi = q11EdgeS002G008082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G008082P03_exact : edge (q11EdgeS002G008082X - pinnedEdge 3) q11EdgeS002G008082Y = q11EdgeS002G008082P03 := by
  rw [q11EdgeS002G008082P03U_exact]
  exact q11EdgeS002G008082P03AtU_exact

end Li2Lean.P0.Q11Data
end
