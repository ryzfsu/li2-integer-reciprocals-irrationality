/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G000.Coordinates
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
def q11EdgeS000G000082P03U : Rat := ((89069994299628233631 : Rat) / 50000007353420751250)
def q11EdgeS000G000082P03LogArgument : Rat := ((7933465812639494114770864816833119444161 : Rat) / 2500000735342129197796744914114376562500)
def q11EdgeS000G000082P03AtanArgument : Rat := ((89069994299628233631 : Rat) / 43910177500000000)
theorem q11EdgeS000G000082P03U_exact : q11EdgeS000G000082X - pinnedEdge 3 = q11EdgeS000G000082P03U := by
  have hBridge1 : q11EdgeS000G000082X = N3.frac (481279995582064812649) (200000029413683005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50000007353420751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481279995582064812649 : Int) * 32 - (20 : Int) * 200000029413683005000) * (50000007353420751250 : Int) = (89069994299628233631 : Int) * 200000029413683005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G000082X - pinnedEdge 3) = N3.frac (89069994299628233631) (50000007353420751250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G000082P03U = N3.frac (89069994299628233631) (50000007353420751250) := rfl
  have hInt9 : (50000007353420751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50000007353420751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (89069994299628233631 : Int) * 50000007353420751250 = (89069994299628233631 : Int) * 50000007353420751250 := rfl
  have hBridge12 : (q11EdgeS000G000082X - pinnedEdge 3) = q11EdgeS000G000082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G000082P03LogArgument_exact : q11EdgeS000G000082P03U ^ 2 + q11EdgeS000G000082Y ^ 2 = q11EdgeS000G000082P03LogArgument := by
  have hBridge1 : q11EdgeS000G000082P03U = N3.frac (89069994299628233631) (50000007353420751250) := rfl
  have hInt2 : (50000007353420751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50000007353420751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500000735342129197796744914114376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89069994299628233631 : Int) * (89069994299628233631 : Int) * (2500000735342129197796744914114376562500 : Int) = (7933463884535806033264614816833119444161 : Int) * 50000007353420751250 * 50000007353420751250 := rfl
  have hBridge6 : (q11EdgeS000G000082P03U * q11EdgeS000G000082P03U) = N3.frac (7933463884535806033264614816833119444161) (2500000735342129197796744914114376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P03U ^ 2) = (q11EdgeS000G000082P03U * q11EdgeS000G000082P03U) := pow_two q11EdgeS000G000082P03U
  have hBridge8 : (q11EdgeS000G000082P03U ^ 2) = N3.frac (7933463884535806033264614816833119444161) (2500000735342129197796744914114376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt10 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600000470618962686589916745033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35128142000000 : Int) * (35128142000000 : Int) * (1600000470618962686589916745033201 : Int) = (1233986360372164000000000000 : Int) * 40000005882736601 * 40000005882736601 := rfl
  have hBridge14 : (q11EdgeS000G000082Y * q11EdgeS000G000082Y) = N3.frac (1233986360372164000000000000) (1600000470618962686589916745033201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G000082Y ^ 2) = (q11EdgeS000G000082Y * q11EdgeS000G000082Y) := pow_two q11EdgeS000G000082Y
  have hBridge16 : (q11EdgeS000G000082Y ^ 2) = N3.frac (1233986360372164000000000000) (1600000470618962686589916745033201) := hBridge15.trans hBridge14
  have hInt17 : (2500000735342129197796744914114376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1600000470618962686589916745033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2500000735342129197796744914114376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7933463884535806033264614816833119444161 : Int) * 1600000470618962686589916745033201 + (1233986360372164000000000000 : Int) * 2500000735342129197796744914114376562500) * (2500000735342129197796744914114376562500 : Int) = (7933465812639494114770864816833119444161 : Int) * 2500000735342129197796744914114376562500 * 1600000470618962686589916745033201 := rfl
  have hBridge21 : ((q11EdgeS000G000082P03U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = N3.frac (7933465812639494114770864816833119444161) (2500000735342129197796744914114376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G000082P03LogArgument = N3.frac (7933465812639494114770864816833119444161) (2500000735342129197796744914114376562500) := rfl
  have hInt23 : (2500000735342129197796744914114376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2500000735342129197796744914114376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7933465812639494114770864816833119444161 : Int) * 2500000735342129197796744914114376562500 = (7933465812639494114770864816833119444161 : Int) * 2500000735342129197796744914114376562500 := rfl
  have hBridge26 : ((q11EdgeS000G000082P03U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = q11EdgeS000G000082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G000082P03AtanArgument_exact : q11EdgeS000G000082P03U / q11EdgeS000G000082Y = q11EdgeS000G000082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G000082P03U = N3.frac (89069994299628233631) (50000007353420751250) := rfl
  have hBridge2 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt3 : (50000007353420751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43910177500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35128142000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89069994299628233631 : Int) * 40000005882736601 * (43910177500000000 : Int) = (89069994299628233631 : Int) * 50000007353420751250 * (35128142000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G000082P03U / q11EdgeS000G000082Y) = N3.frac (89069994299628233631) (43910177500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G000082P03AtanArgument = N3.frac (89069994299628233631) (43910177500000000) := rfl
  have hInt10 : (43910177500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43910177500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89069994299628233631 : Int) * 43910177500000000 = (89069994299628233631 : Int) * 43910177500000000 := rfl
  have hBridge13 : (q11EdgeS000G000082P03U / q11EdgeS000G000082Y) = q11EdgeS000G000082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G000082P03LogK : Int := 2
def q11EdgeS000G000082P03LogDown : Rat := ((436146767191 : Rat) / 549755813888)
def q11EdgeS000G000082P03LogUp : Rat := ((872293534383 : Rat) / 1099511627776)
def q11EdgeS000G000082P03LogY : Rat := ((-113609046697 : Rat) / 985902581079)
theorem q11EdgeS000G000082P03LogK_exact : logRed q11EdgeS000G000082P03LogArgument = q11EdgeS000G000082P03LogK := by
  have hBridge1 : q11EdgeS000G000082P03LogArgument = N3.frac (7933465812639494114770864816833119444161) (2500000735342129197796744914114376562500) := rfl
  have hInt2 : (2500000735342129197796744914114376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-112054997640200985283289407424210499559 : Int) * 7933465812639494114770864816833119444161 + (355593692572364271842463280329152493098 : Int) * 2500000735342129197796744914114376562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G000082P03LogArgument.num = (7933465812639494114770864816833119444161 : Int) ∧ q11EdgeS000G000082P03LogArgument.den = (2500000735342129197796744914114376562500 : Nat) := N3.canonical hInt2 (-112054997640200985283289407424210499559) (355593692572364271842463280329152493098) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 7933465812639494114770864816833119444161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7933465812639494114770864816833119444161 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7933465812639494114770864816833119444161 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2500000735342129197796744914114376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2500000735342129197796744914114376562500 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2500000735342129197796744914114376562500 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2500000735342129197796744914114376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10000002941368516791186979656457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7933465812639494114770864816833119444161 : Int) * 1 * (10000002941368516791186979656457506250000 : Int) = (7933465812639494114770864816833119444161 : Int) * 2500000735342129197796744914114376562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G000082P03LogArgument / pow2z (2 : Int)) = N3.frac (7933465812639494114770864816833119444161) (10000002941368516791186979656457506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10000002941368516791186979656457506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000002941368516791186979656457506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7933465812639494114770864816833119444161 : Int) * 3 ≤ (4 : Int) * 10000002941368516791186979656457506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16199614327555584820435324175330666667517 rfl
  have hBridge42 : (q11EdgeS000G000082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10000002941368516791186979656457506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000002941368516791186979656457506249999 rfl
  have hInt45 : (2 : Int) * 10000002941368516791186979656457506250000 ≤ (7933465812639494114770864816833119444161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3800391555181448761938635137584345832483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G000082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G000082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G000082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7933465812639494114770864816833119444161 : Int) - (Nat.log2 2500000735342129197796744914114376562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G000082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G000082P03LogDown_exact : rdn (q11EdgeS000G000082P03LogArgument / pow2z q11EdgeS000G000082P03LogK) = q11EdgeS000G000082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G000082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G000082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P03LogArgument = N3.frac (7933465812639494114770864816833119444161) (2500000735342129197796744914114376562500) := rfl
  have hInt10 : (2500000735342129197796744914114376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10000002941368516791186979656457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7933465812639494114770864816833119444161 : Int) * 1 * (10000002941368516791186979656457506250000 : Int) = (7933465812639494114770864816833119444161 : Int) * 2500000735342129197796744914114376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P03LogArgument / pow2z q11EdgeS000G000082P03LogK) = N3.frac (7933465812639494114770864816833119444161) (10000002941368516791186979656457506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10000002941368516791186979656457506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872293534382 : Int) * 10000002941368516791186979656457506250000 ≤ (7933465812639494114770864816833119444161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3757377471281786464580968990942561115936 rfl
  have hInt18 : (7933465812639494114770864816833119444161 : Int) * 1099511627776 < ((872293534382 : Int)+1) * 10000002941368516791186979656457506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6242625470086730326606010665514945134063 rfl
  have hBridge19 : (rdn (q11EdgeS000G000082P03LogArgument / pow2z q11EdgeS000G000082P03LogK)) = N3.frac (872293534382) 1099511627776 := root129_rdn_cert (872293534382 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082P03LogDown = N3.frac (436146767191) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872293534382 : Int) * 549755813888 = (436146767191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G000082P03LogArgument / pow2z q11EdgeS000G000082P03LogK)) = q11EdgeS000G000082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082P03LogUp_exact : rup (q11EdgeS000G000082P03LogArgument / pow2z q11EdgeS000G000082P03LogK) = q11EdgeS000G000082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G000082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G000082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P03LogArgument = N3.frac (7933465812639494114770864816833119444161) (2500000735342129197796744914114376562500) := rfl
  have hInt10 : (2500000735342129197796744914114376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10000002941368516791186979656457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7933465812639494114770864816833119444161 : Int) * 1 * (10000002941368516791186979656457506250000 : Int) = (7933465812639494114770864816833119444161 : Int) * 2500000735342129197796744914114376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P03LogArgument / pow2z q11EdgeS000G000082P03LogK) = N3.frac (7933465812639494114770864816833119444161) (10000002941368516791186979656457506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10000002941368516791186979656457506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872293534383 : Int)-1) * 10000002941368516791186979656457506250000 < (7933465812639494114770864816833119444161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3757377471281786464580968990942561115935 rfl
  have hInt18 : (7933465812639494114770864816833119444161 : Int) * 1099511627776 ≤ (872293534383 : Int) * 10000002941368516791186979656457506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6242625470086730326606010665514945134064 rfl
  have hBridge19 : (rup (q11EdgeS000G000082P03LogArgument / pow2z q11EdgeS000G000082P03LogK)) = N3.frac (872293534383) 1099511627776 := root129_rup_cert (872293534383 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082P03LogUp = N3.frac (872293534383) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872293534383 : Int) * 1099511627776 = (872293534383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G000082P03LogArgument / pow2z q11EdgeS000G000082P03LogK)) = q11EdgeS000G000082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082P03LogY_exact : logCoordinate q11EdgeS000G000082P03LogDown = q11EdgeS000G000082P03LogY := by
  have hBridge1 : q11EdgeS000G000082P03LogDown = N3.frac (436146767191) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((436146767191 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-113609046697 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G000082P03LogDown - (1 : Rat)) = N3.frac (-113609046697) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((436146767191 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985902581079 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G000082P03LogDown + (1 : Rat)) = N3.frac (985902581079) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-113609046697 : Int) * 549755813888 * (985902581079 : Int) = (-113609046697 : Int) * 549755813888 * (985902581079 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G000082P03LogDown - (1 : Rat)) / (q11EdgeS000G000082P03LogDown + (1 : Rat))) = N3.frac (-113609046697) (985902581079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G000082P03LogDown = ((q11EdgeS000G000082P03LogDown - (1 : Rat)) / (q11EdgeS000G000082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G000082P03LogDown = N3.frac (-113609046697) (985902581079) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G000082P03LogY = N3.frac (-113609046697) (985902581079) := rfl
  have hInt23 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-113609046697 : Int) * 985902581079 = (-113609046697 : Int) * 985902581079 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G000082P03LogDown = q11EdgeS000G000082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G000082P03LogH0 : Rat := ((335532209112655263326669388691862204132703259273084714444224339864383618877169112280081357308150142748794366613747042201292 : Rat) / 334041761692871026196140705434115395915532532849321861665033541305929644064707774240577969536781273446933487018355816322385)
def q11EdgeS000G000082P03LogH1 : Rat := ((115475759735253945277143869765430305530061934070666404443322169450879861560424586731713825002843723 : Rat) / 343662985206694055285577211987101569252968234776301536930783481623735704728752917138298040241345985)
def q11EdgeS000G000082P03LogH2 : Rat := ((71389961036032439223793506596414036513008074277124772399297509398333277792 : Rat) / 353561323598111494749382926032340496880025284786437902929989860733487265585)
def q11EdgeS000G000082P03LogH3 : Rat := ((10501208693235598793577823805697597464502806984215 : Rat) / 72748951691299912857178652296021186825803028128237)
def q11EdgeS000G000082P03LogH4 : Rat := ((1200911781398131777370548 : Rat) / 10692042893160575856846651)
def q11EdgeS000G000082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082P03LogP1 : Rat := ((12907015491401126609809 : Rat) / 972003899378234168804241)
def q11EdgeS000G000082P03LogP2 : Rat := ((166591048895268665814475053659534861735016481 : Rat) / 944791580406492374768553925922353075659779586081)
def q11EdgeS000G000082P03LogP3 : Rat := ((2150193248819995208942216124235059652301853435422921891726271262129 : Rat) / 918341100254835051297098509174910381506559181263475072545428209697369521)
def q11EdgeS000G000082P03LogP4 : Rat := ((27752577572025795360696329507226509212462881140761945764672404480524292798337509341623361 : Rat) / 892631130406997546196304446719744335721995415003380615404632419801910921373384200359215688938561)
def q11EdgeS000G000082P03LogP5 : Rat := ((358202948648448406327031453305945869831896358352954927531174926994046222678731063455754330348051497410486148049 : Rat) / 867640939462002665444521312815884145235149435972264575753333873521895179388851361663838881913717593368658407839885237201)
def q11EdgeS000G000082P03LogP6 : Rat := ((4623331007271085827992196807662097536947280215195810690229230957260910137508082192676886816946696085148176038874576678072450629612641 : Rat) / 843350376417261002718408646817689412871798465610459415610521967733760221781476201403185964749392485481805184763427599445838723186760026819769441)
theorem q11EdgeS000G000082P03LogH6_exact : hsum (q11EdgeS000G000082P03LogY ^ 2) 6 0 = q11EdgeS000G000082P03LogH6 := by
  have hBridge1 : q11EdgeS000G000082P03LogY = N3.frac (-113609046697) (985902581079) := rfl
  have hInt2 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113609046697 : Int) * (-113609046697 : Int) * (972003899378234168804241 : Int) = (12907015491401126609809 : Int) * 985902581079 * 985902581079 := rfl
  have hBridge6 : (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) = N3.frac (12907015491401126609809) (972003899378234168804241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P03LogY ^ 2) = (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) := pow_two q11EdgeS000G000082P03LogY
  have hBridge8 : (q11EdgeS000G000082P03LogY ^ 2) = N3.frac (12907015491401126609809) (972003899378234168804241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G000082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G000082P03LogH5_exact : hsum (q11EdgeS000G000082P03LogY ^ 2) 5 1 = q11EdgeS000G000082P03LogH5 := by
  have hBridge1 : q11EdgeS000G000082P03LogY = N3.frac (-113609046697) (985902581079) := rfl
  have hInt2 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113609046697 : Int) * (-113609046697 : Int) * (972003899378234168804241 : Int) = (12907015491401126609809 : Int) * 985902581079 * 985902581079 := rfl
  have hBridge6 : (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) = N3.frac (12907015491401126609809) (972003899378234168804241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P03LogY ^ 2) = (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) := pow_two q11EdgeS000G000082P03LogY
  have hBridge8 : (q11EdgeS000G000082P03LogY ^ 2) = N3.frac (12907015491401126609809) (972003899378234168804241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12907015491401126609809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 972003899378234168804241 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G000082P03LogY ^ 2) * q11EdgeS000G000082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082P03LogY ^ 2) * q11EdgeS000G000082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082P03LogY ^ 2) * q11EdgeS000G000082P03LogH6)) = q11EdgeS000G000082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P03LogY ^ 2) 5 0 q11EdgeS000G000082P03LogH6 q11EdgeS000G000082P03LogH5 q11EdgeS000G000082P03LogH6_exact hBridge32
theorem q11EdgeS000G000082P03LogH4_exact : hsum (q11EdgeS000G000082P03LogY ^ 2) 4 2 = q11EdgeS000G000082P03LogH4 := by
  have hBridge1 : q11EdgeS000G000082P03LogY = N3.frac (-113609046697) (985902581079) := rfl
  have hInt2 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113609046697 : Int) * (-113609046697 : Int) * (972003899378234168804241 : Int) = (12907015491401126609809 : Int) * 985902581079 * 985902581079 := rfl
  have hBridge6 : (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) = N3.frac (12907015491401126609809) (972003899378234168804241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P03LogY ^ 2) = (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) := pow_two q11EdgeS000G000082P03LogY
  have hBridge8 : (q11EdgeS000G000082P03LogY ^ 2) = N3.frac (12907015491401126609809) (972003899378234168804241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P03LogH4 = N3.frac (1200911781398131777370548) (10692042893160575856846651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10692042893160575856846651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12907015491401126609809 : Int) * (1 : Int) * (10692042893160575856846651 : Int) = (12907015491401126609809 : Int) * 972003899378234168804241 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G000082P03LogY ^ 2) * q11EdgeS000G000082P03LogH5) = N3.frac (12907015491401126609809) (10692042893160575856846651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10692042893160575856846651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10692042893160575856846651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10692042893160575856846651 + (12907015491401126609809 : Int) * 9) * (10692042893160575856846651 : Int) = (1200911781398131777370548 : Int) * 9 * 10692042893160575856846651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082P03LogY ^ 2) * q11EdgeS000G000082P03LogH5)) = N3.frac (1200911781398131777370548) (10692042893160575856846651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10692042893160575856846651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10692042893160575856846651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1200911781398131777370548 : Int) * 10692042893160575856846651 = (1200911781398131777370548 : Int) * 10692042893160575856846651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082P03LogY ^ 2) * q11EdgeS000G000082P03LogH5)) = q11EdgeS000G000082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P03LogY ^ 2) 4 1 q11EdgeS000G000082P03LogH5 q11EdgeS000G000082P03LogH4 q11EdgeS000G000082P03LogH5_exact hBridge32
theorem q11EdgeS000G000082P03LogH3_exact : hsum (q11EdgeS000G000082P03LogY ^ 2) 3 3 = q11EdgeS000G000082P03LogH3 := by
  have hBridge1 : q11EdgeS000G000082P03LogY = N3.frac (-113609046697) (985902581079) := rfl
  have hInt2 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113609046697 : Int) * (-113609046697 : Int) * (972003899378234168804241 : Int) = (12907015491401126609809 : Int) * 985902581079 * 985902581079 := rfl
  have hBridge6 : (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) = N3.frac (12907015491401126609809) (972003899378234168804241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P03LogY ^ 2) = (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) := pow_two q11EdgeS000G000082P03LogY
  have hBridge8 : (q11EdgeS000G000082P03LogY ^ 2) = N3.frac (12907015491401126609809) (972003899378234168804241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P03LogH3 = N3.frac (10501208693235598793577823805697597464502806984215) (72748951691299912857178652296021186825803028128237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P03LogH4 = N3.frac (1200911781398131777370548) (10692042893160575856846651) := rfl
  have hInt19 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10692042893160575856846651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10392707384471416122454093185145883832257575446891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12907015491401126609809 : Int) * (1200911781398131777370548 : Int) * (10392707384471416122454093185145883832257575446891 : Int) = (15500186966311810160532945793101947463604505332 : Int) * 972003899378234168804241 * 10692042893160575856846651 := rfl
  have hBridge23 : ((q11EdgeS000G000082P03LogY ^ 2) * q11EdgeS000G000082P03LogH4) = N3.frac (15500186966311810160532945793101947463604505332) (10392707384471416122454093185145883832257575446891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10392707384471416122454093185145883832257575446891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72748951691299912857178652296021186825803028128237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10392707384471416122454093185145883832257575446891 + (15500186966311810160532945793101947463604505332 : Int) * 7) * (72748951691299912857178652296021186825803028128237 : Int) = (10501208693235598793577823805697597464502806984215 : Int) * 7 * 10392707384471416122454093185145883832257575446891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082P03LogY ^ 2) * q11EdgeS000G000082P03LogH4)) = N3.frac (10501208693235598793577823805697597464502806984215) (72748951691299912857178652296021186825803028128237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72748951691299912857178652296021186825803028128237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72748951691299912857178652296021186825803028128237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10501208693235598793577823805697597464502806984215 : Int) * 72748951691299912857178652296021186825803028128237 = (10501208693235598793577823805697597464502806984215 : Int) * 72748951691299912857178652296021186825803028128237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082P03LogY ^ 2) * q11EdgeS000G000082P03LogH4)) = q11EdgeS000G000082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P03LogY ^ 2) 3 2 q11EdgeS000G000082P03LogH4 q11EdgeS000G000082P03LogH3 q11EdgeS000G000082P03LogH4_exact hBridge32
theorem q11EdgeS000G000082P03LogH2_exact : hsum (q11EdgeS000G000082P03LogY ^ 2) 2 4 = q11EdgeS000G000082P03LogH2 := by
  have hBridge1 : q11EdgeS000G000082P03LogY = N3.frac (-113609046697) (985902581079) := rfl
  have hInt2 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113609046697 : Int) * (-113609046697 : Int) * (972003899378234168804241 : Int) = (12907015491401126609809 : Int) * 985902581079 * 985902581079 := rfl
  have hBridge6 : (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) = N3.frac (12907015491401126609809) (972003899378234168804241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P03LogY ^ 2) = (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) := pow_two q11EdgeS000G000082P03LogY
  have hBridge8 : (q11EdgeS000G000082P03LogY ^ 2) = N3.frac (12907015491401126609809) (972003899378234168804241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P03LogH2 = N3.frac (71389961036032439223793506596414036513008074277124772399297509398333277792) (353561323598111494749382926032340496880025284786437902929989860733487265585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P03LogH3 = N3.frac (10501208693235598793577823805697597464502806984215) (72748951691299912857178652296021186825803028128237) := rfl
  have hInt19 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72748951691299912857178652296021186825803028128237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70712264719622298949876585206468099376005056957287580585997972146697453117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12907015491401126609809 : Int) * (10501208693235598793577823805697597464502806984215 : Int) * (70712264719622298949876585206468099376005056957287580585997972146697453117 : Int) = (135539263282028054783384277989187427400603463967438362659907450327164935 : Int) * 972003899378234168804241 * 72748951691299912857178652296021186825803028128237 := rfl
  have hBridge23 : ((q11EdgeS000G000082P03LogY ^ 2) * q11EdgeS000G000082P03LogH3) = N3.frac (135539263282028054783384277989187427400603463967438362659907450327164935) (70712264719622298949876585206468099376005056957287580585997972146697453117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70712264719622298949876585206468099376005056957287580585997972146697453117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353561323598111494749382926032340496880025284786437902929989860733487265585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70712264719622298949876585206468099376005056957287580585997972146697453117 + (135539263282028054783384277989187427400603463967438362659907450327164935 : Int) * 5) * (353561323598111494749382926032340496880025284786437902929989860733487265585 : Int) = (71389961036032439223793506596414036513008074277124772399297509398333277792 : Int) * 5 * 70712264719622298949876585206468099376005056957287580585997972146697453117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082P03LogY ^ 2) * q11EdgeS000G000082P03LogH3)) = N3.frac (71389961036032439223793506596414036513008074277124772399297509398333277792) (353561323598111494749382926032340496880025284786437902929989860733487265585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353561323598111494749382926032340496880025284786437902929989860733487265585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353561323598111494749382926032340496880025284786437902929989860733487265585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71389961036032439223793506596414036513008074277124772399297509398333277792 : Int) * 353561323598111494749382926032340496880025284786437902929989860733487265585 = (71389961036032439223793506596414036513008074277124772399297509398333277792 : Int) * 353561323598111494749382926032340496880025284786437902929989860733487265585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082P03LogY ^ 2) * q11EdgeS000G000082P03LogH3)) = q11EdgeS000G000082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P03LogY ^ 2) 2 3 q11EdgeS000G000082P03LogH3 q11EdgeS000G000082P03LogH2 q11EdgeS000G000082P03LogH3_exact hBridge32
theorem q11EdgeS000G000082P03LogH1_exact : hsum (q11EdgeS000G000082P03LogY ^ 2) 1 5 = q11EdgeS000G000082P03LogH1 := by
  have hBridge1 : q11EdgeS000G000082P03LogY = N3.frac (-113609046697) (985902581079) := rfl
  have hInt2 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113609046697 : Int) * (-113609046697 : Int) * (972003899378234168804241 : Int) = (12907015491401126609809 : Int) * 985902581079 * 985902581079 := rfl
  have hBridge6 : (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) = N3.frac (12907015491401126609809) (972003899378234168804241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P03LogY ^ 2) = (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) := pow_two q11EdgeS000G000082P03LogY
  have hBridge8 : (q11EdgeS000G000082P03LogY ^ 2) = N3.frac (12907015491401126609809) (972003899378234168804241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P03LogH1 = N3.frac (115475759735253945277143869765430305530061934070666404443322169450879861560424586731713825002843723) (343662985206694055285577211987101569252968234776301536930783481623735704728752917138298040241345985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P03LogH2 = N3.frac (71389961036032439223793506596414036513008074277124772399297509398333277792) (353561323598111494749382926032340496880025284786437902929989860733487265585) := rfl
  have hInt19 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353561323598111494749382926032340496880025284786437902929989860733487265585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (343662985206694055285577211987101569252968234776301536930783481623735704728752917138298040241345985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12907015491401126609809 : Int) * (71389961036032439223793506596414036513008074277124772399297509398333277792 : Int) * (343662985206694055285577211987101569252968234776301536930783481623735704728752917138298040241345985 : Int) = (921431333022593515284799103063115779072522478565892133061008909634626650840281018947811589061728 : Int) * 972003899378234168804241 * 353561323598111494749382926032340496880025284786437902929989860733487265585 := rfl
  have hBridge23 : ((q11EdgeS000G000082P03LogY ^ 2) * q11EdgeS000G000082P03LogH2) = N3.frac (921431333022593515284799103063115779072522478565892133061008909634626650840281018947811589061728) (343662985206694055285577211987101569252968234776301536930783481623735704728752917138298040241345985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (343662985206694055285577211987101569252968234776301536930783481623735704728752917138298040241345985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (343662985206694055285577211987101569252968234776301536930783481623735704728752917138298040241345985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 343662985206694055285577211987101569252968234776301536930783481623735704728752917138298040241345985 + (921431333022593515284799103063115779072522478565892133061008909634626650840281018947811589061728 : Int) * 3) * (343662985206694055285577211987101569252968234776301536930783481623735704728752917138298040241345985 : Int) = (115475759735253945277143869765430305530061934070666404443322169450879861560424586731713825002843723 : Int) * 3 * 343662985206694055285577211987101569252968234776301536930783481623735704728752917138298040241345985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082P03LogY ^ 2) * q11EdgeS000G000082P03LogH2)) = N3.frac (115475759735253945277143869765430305530061934070666404443322169450879861560424586731713825002843723) (343662985206694055285577211987101569252968234776301536930783481623735704728752917138298040241345985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (343662985206694055285577211987101569252968234776301536930783481623735704728752917138298040241345985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (343662985206694055285577211987101569252968234776301536930783481623735704728752917138298040241345985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115475759735253945277143869765430305530061934070666404443322169450879861560424586731713825002843723 : Int) * 343662985206694055285577211987101569252968234776301536930783481623735704728752917138298040241345985 = (115475759735253945277143869765430305530061934070666404443322169450879861560424586731713825002843723 : Int) * 343662985206694055285577211987101569252968234776301536930783481623735704728752917138298040241345985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082P03LogY ^ 2) * q11EdgeS000G000082P03LogH2)) = q11EdgeS000G000082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P03LogY ^ 2) 1 4 q11EdgeS000G000082P03LogH2 q11EdgeS000G000082P03LogH1 q11EdgeS000G000082P03LogH2_exact hBridge32
theorem q11EdgeS000G000082P03LogH0_exact : hsum (q11EdgeS000G000082P03LogY ^ 2) 0 6 = q11EdgeS000G000082P03LogH0 := by
  have hBridge1 : q11EdgeS000G000082P03LogY = N3.frac (-113609046697) (985902581079) := rfl
  have hInt2 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113609046697 : Int) * (-113609046697 : Int) * (972003899378234168804241 : Int) = (12907015491401126609809 : Int) * 985902581079 * 985902581079 := rfl
  have hBridge6 : (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) = N3.frac (12907015491401126609809) (972003899378234168804241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P03LogY ^ 2) = (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) := pow_two q11EdgeS000G000082P03LogY
  have hBridge8 : (q11EdgeS000G000082P03LogY ^ 2) = N3.frac (12907015491401126609809) (972003899378234168804241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P03LogH0 = N3.frac (335532209112655263326669388691862204132703259273084714444224339864383618877169112280081357308150142748794366613747042201292) (334041761692871026196140705434115395915532532849321861665033541305929644064707774240577969536781273446933487018355816322385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P03LogH1 = N3.frac (115475759735253945277143869765430305530061934070666404443322169450879861560424586731713825002843723) (343662985206694055285577211987101569252968234776301536930783481623735704728752917138298040241345985) := rfl
  have hInt19 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (343662985206694055285577211987101569252968234776301536930783481623735704728752917138298040241345985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (334041761692871026196140705434115395915532532849321861665033541305929644064707774240577969536781273446933487018355816322385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12907015491401126609809 : Int) * (115475759735253945277143869765430305530061934070666404443322169450879861560424586731713825002843723 : Int) * (334041761692871026196140705434115395915532532849321861665033541305929644064707774240577969536781273446933487018355816322385 : Int) = (1490447419784237130528683257746808217170726423762852779190798558453974812461338039503387771368869301860879595391225878907 : Int) * 972003899378234168804241 * 343662985206694055285577211987101569252968234776301536930783481623735704728752917138298040241345985 := rfl
  have hBridge23 : ((q11EdgeS000G000082P03LogY ^ 2) * q11EdgeS000G000082P03LogH1) = N3.frac (1490447419784237130528683257746808217170726423762852779190798558453974812461338039503387771368869301860879595391225878907) (334041761692871026196140705434115395915532532849321861665033541305929644064707774240577969536781273446933487018355816322385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (334041761692871026196140705434115395915532532849321861665033541305929644064707774240577969536781273446933487018355816322385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (334041761692871026196140705434115395915532532849321861665033541305929644064707774240577969536781273446933487018355816322385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 334041761692871026196140705434115395915532532849321861665033541305929644064707774240577969536781273446933487018355816322385 + (1490447419784237130528683257746808217170726423762852779190798558453974812461338039503387771368869301860879595391225878907 : Int) * 1) * (334041761692871026196140705434115395915532532849321861665033541305929644064707774240577969536781273446933487018355816322385 : Int) = (335532209112655263326669388691862204132703259273084714444224339864383618877169112280081357308150142748794366613747042201292 : Int) * 1 * 334041761692871026196140705434115395915532532849321861665033541305929644064707774240577969536781273446933487018355816322385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082P03LogY ^ 2) * q11EdgeS000G000082P03LogH1)) = N3.frac (335532209112655263326669388691862204132703259273084714444224339864383618877169112280081357308150142748794366613747042201292) (334041761692871026196140705434115395915532532849321861665033541305929644064707774240577969536781273446933487018355816322385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (334041761692871026196140705434115395915532532849321861665033541305929644064707774240577969536781273446933487018355816322385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (334041761692871026196140705434115395915532532849321861665033541305929644064707774240577969536781273446933487018355816322385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (335532209112655263326669388691862204132703259273084714444224339864383618877169112280081357308150142748794366613747042201292 : Int) * 334041761692871026196140705434115395915532532849321861665033541305929644064707774240577969536781273446933487018355816322385 = (335532209112655263326669388691862204132703259273084714444224339864383618877169112280081357308150142748794366613747042201292 : Int) * 334041761692871026196140705434115395915532532849321861665033541305929644064707774240577969536781273446933487018355816322385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082P03LogY ^ 2) * q11EdgeS000G000082P03LogH1)) = q11EdgeS000G000082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P03LogY ^ 2) 0 5 q11EdgeS000G000082P03LogH1 q11EdgeS000G000082P03LogH0 q11EdgeS000G000082P03LogH1_exact hBridge32
theorem q11EdgeS000G000082P03LogP0_exact : (q11EdgeS000G000082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G000082P03LogP0 := by
  have hBridge1 : q11EdgeS000G000082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G000082P03LogP1_exact : (q11EdgeS000G000082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G000082P03LogP1 := by
  have hBridge1 : q11EdgeS000G000082P03LogP1 = N3.frac (12907015491401126609809) (972003899378234168804241) := rfl
  have hBridge2 : q11EdgeS000G000082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082P03LogY = N3.frac (-113609046697) (985902581079) := rfl
  have hInt4 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113609046697 : Int) * (-113609046697 : Int) * (972003899378234168804241 : Int) = (12907015491401126609809 : Int) * 985902581079 * 985902581079 := rfl
  have hBridge8 : (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) = N3.frac (12907015491401126609809) (972003899378234168804241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P03LogY ^ 2) = (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) := pow_two q11EdgeS000G000082P03LogY
  have hBridge10 : (q11EdgeS000G000082P03LogY ^ 2) = N3.frac (12907015491401126609809) (972003899378234168804241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12907015491401126609809 : Int) * (972003899378234168804241 : Int) = (12907015491401126609809 : Int) * 1 * 972003899378234168804241 := rfl
  have hBridge15 : (q11EdgeS000G000082P03LogP0 * (q11EdgeS000G000082P03LogY ^ 2)) = N3.frac (12907015491401126609809) (972003899378234168804241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12907015491401126609809 : Int) * 972003899378234168804241 = (12907015491401126609809 : Int) * 972003899378234168804241 := rfl
  have hBridge19 : (q11EdgeS000G000082P03LogP0 * (q11EdgeS000G000082P03LogY ^ 2)) = q11EdgeS000G000082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P03LogY ^ 2) 0 q11EdgeS000G000082P03LogP0 q11EdgeS000G000082P03LogP1 q11EdgeS000G000082P03LogP0_exact hBridge19
theorem q11EdgeS000G000082P03LogP2_exact : (q11EdgeS000G000082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G000082P03LogP2 := by
  have hBridge1 : q11EdgeS000G000082P03LogP2 = N3.frac (166591048895268665814475053659534861735016481) (944791580406492374768553925922353075659779586081) := rfl
  have hBridge2 : q11EdgeS000G000082P03LogP1 = N3.frac (12907015491401126609809) (972003899378234168804241) := rfl
  have hBridge3 : q11EdgeS000G000082P03LogY = N3.frac (-113609046697) (985902581079) := rfl
  have hInt4 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113609046697 : Int) * (-113609046697 : Int) * (972003899378234168804241 : Int) = (12907015491401126609809 : Int) * 985902581079 * 985902581079 := rfl
  have hBridge8 : (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) = N3.frac (12907015491401126609809) (972003899378234168804241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P03LogY ^ 2) = (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) := pow_two q11EdgeS000G000082P03LogY
  have hBridge10 : (q11EdgeS000G000082P03LogY ^ 2) = N3.frac (12907015491401126609809) (972003899378234168804241) := hBridge9.trans hBridge8
  have hInt11 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (944791580406492374768553925922353075659779586081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12907015491401126609809 : Int) * (12907015491401126609809 : Int) * (944791580406492374768553925922353075659779586081 : Int) = (166591048895268665814475053659534861735016481 : Int) * 972003899378234168804241 * 972003899378234168804241 := rfl
  have hBridge15 : (q11EdgeS000G000082P03LogP1 * (q11EdgeS000G000082P03LogY ^ 2)) = N3.frac (166591048895268665814475053659534861735016481) (944791580406492374768553925922353075659779586081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (944791580406492374768553925922353075659779586081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (944791580406492374768553925922353075659779586081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166591048895268665814475053659534861735016481 : Int) * 944791580406492374768553925922353075659779586081 = (166591048895268665814475053659534861735016481 : Int) * 944791580406492374768553925922353075659779586081 := rfl
  have hBridge19 : (q11EdgeS000G000082P03LogP1 * (q11EdgeS000G000082P03LogY ^ 2)) = q11EdgeS000G000082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P03LogY ^ 2) 1 q11EdgeS000G000082P03LogP1 q11EdgeS000G000082P03LogP2 q11EdgeS000G000082P03LogP1_exact hBridge19
theorem q11EdgeS000G000082P03LogP3_exact : (q11EdgeS000G000082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G000082P03LogP3 := by
  have hBridge1 : q11EdgeS000G000082P03LogP3 = N3.frac (2150193248819995208942216124235059652301853435422921891726271262129) (918341100254835051297098509174910381506559181263475072545428209697369521) := rfl
  have hBridge2 : q11EdgeS000G000082P03LogP2 = N3.frac (166591048895268665814475053659534861735016481) (944791580406492374768553925922353075659779586081) := rfl
  have hBridge3 : q11EdgeS000G000082P03LogY = N3.frac (-113609046697) (985902581079) := rfl
  have hInt4 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113609046697 : Int) * (-113609046697 : Int) * (972003899378234168804241 : Int) = (12907015491401126609809 : Int) * 985902581079 * 985902581079 := rfl
  have hBridge8 : (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) = N3.frac (12907015491401126609809) (972003899378234168804241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P03LogY ^ 2) = (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) := pow_two q11EdgeS000G000082P03LogY
  have hBridge10 : (q11EdgeS000G000082P03LogY ^ 2) = N3.frac (12907015491401126609809) (972003899378234168804241) := hBridge9.trans hBridge8
  have hInt11 : (944791580406492374768553925922353075659779586081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (918341100254835051297098509174910381506559181263475072545428209697369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166591048895268665814475053659534861735016481 : Int) * (12907015491401126609809 : Int) * (918341100254835051297098509174910381506559181263475072545428209697369521 : Int) = (2150193248819995208942216124235059652301853435422921891726271262129 : Int) * 944791580406492374768553925922353075659779586081 * 972003899378234168804241 := rfl
  have hBridge15 : (q11EdgeS000G000082P03LogP2 * (q11EdgeS000G000082P03LogY ^ 2)) = N3.frac (2150193248819995208942216124235059652301853435422921891726271262129) (918341100254835051297098509174910381506559181263475072545428209697369521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (918341100254835051297098509174910381506559181263475072545428209697369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (918341100254835051297098509174910381506559181263475072545428209697369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2150193248819995208942216124235059652301853435422921891726271262129 : Int) * 918341100254835051297098509174910381506559181263475072545428209697369521 = (2150193248819995208942216124235059652301853435422921891726271262129 : Int) * 918341100254835051297098509174910381506559181263475072545428209697369521 := rfl
  have hBridge19 : (q11EdgeS000G000082P03LogP2 * (q11EdgeS000G000082P03LogY ^ 2)) = q11EdgeS000G000082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P03LogY ^ 2) 2 q11EdgeS000G000082P03LogP2 q11EdgeS000G000082P03LogP3 q11EdgeS000G000082P03LogP2_exact hBridge19
theorem q11EdgeS000G000082P03LogP4_exact : (q11EdgeS000G000082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G000082P03LogP4 := by
  have hBridge1 : q11EdgeS000G000082P03LogP4 = N3.frac (27752577572025795360696329507226509212462881140761945764672404480524292798337509341623361) (892631130406997546196304446719744335721995415003380615404632419801910921373384200359215688938561) := rfl
  have hBridge2 : q11EdgeS000G000082P03LogP3 = N3.frac (2150193248819995208942216124235059652301853435422921891726271262129) (918341100254835051297098509174910381506559181263475072545428209697369521) := rfl
  have hBridge3 : q11EdgeS000G000082P03LogY = N3.frac (-113609046697) (985902581079) := rfl
  have hInt4 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113609046697 : Int) * (-113609046697 : Int) * (972003899378234168804241 : Int) = (12907015491401126609809 : Int) * 985902581079 * 985902581079 := rfl
  have hBridge8 : (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) = N3.frac (12907015491401126609809) (972003899378234168804241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P03LogY ^ 2) = (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) := pow_two q11EdgeS000G000082P03LogY
  have hBridge10 : (q11EdgeS000G000082P03LogY ^ 2) = N3.frac (12907015491401126609809) (972003899378234168804241) := hBridge9.trans hBridge8
  have hInt11 : (918341100254835051297098509174910381506559181263475072545428209697369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (892631130406997546196304446719744335721995415003380615404632419801910921373384200359215688938561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2150193248819995208942216124235059652301853435422921891726271262129 : Int) * (12907015491401126609809 : Int) * (892631130406997546196304446719744335721995415003380615404632419801910921373384200359215688938561 : Int) = (27752577572025795360696329507226509212462881140761945764672404480524292798337509341623361 : Int) * 918341100254835051297098509174910381506559181263475072545428209697369521 * 972003899378234168804241 := rfl
  have hBridge15 : (q11EdgeS000G000082P03LogP3 * (q11EdgeS000G000082P03LogY ^ 2)) = N3.frac (27752577572025795360696329507226509212462881140761945764672404480524292798337509341623361) (892631130406997546196304446719744335721995415003380615404632419801910921373384200359215688938561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (892631130406997546196304446719744335721995415003380615404632419801910921373384200359215688938561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (892631130406997546196304446719744335721995415003380615404632419801910921373384200359215688938561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27752577572025795360696329507226509212462881140761945764672404480524292798337509341623361 : Int) * 892631130406997546196304446719744335721995415003380615404632419801910921373384200359215688938561 = (27752577572025795360696329507226509212462881140761945764672404480524292798337509341623361 : Int) * 892631130406997546196304446719744335721995415003380615404632419801910921373384200359215688938561 := rfl
  have hBridge19 : (q11EdgeS000G000082P03LogP3 * (q11EdgeS000G000082P03LogY ^ 2)) = q11EdgeS000G000082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P03LogY ^ 2) 3 q11EdgeS000G000082P03LogP3 q11EdgeS000G000082P03LogP4 q11EdgeS000G000082P03LogP3_exact hBridge19
theorem q11EdgeS000G000082P03LogP5_exact : (q11EdgeS000G000082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G000082P03LogP5 := by
  have hBridge1 : q11EdgeS000G000082P03LogP5 = N3.frac (358202948648448406327031453305945869831896358352954927531174926994046222678731063455754330348051497410486148049) (867640939462002665444521312815884145235149435972264575753333873521895179388851361663838881913717593368658407839885237201) := rfl
  have hBridge2 : q11EdgeS000G000082P03LogP4 = N3.frac (27752577572025795360696329507226509212462881140761945764672404480524292798337509341623361) (892631130406997546196304446719744335721995415003380615404632419801910921373384200359215688938561) := rfl
  have hBridge3 : q11EdgeS000G000082P03LogY = N3.frac (-113609046697) (985902581079) := rfl
  have hInt4 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113609046697 : Int) * (-113609046697 : Int) * (972003899378234168804241 : Int) = (12907015491401126609809 : Int) * 985902581079 * 985902581079 := rfl
  have hBridge8 : (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) = N3.frac (12907015491401126609809) (972003899378234168804241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P03LogY ^ 2) = (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) := pow_two q11EdgeS000G000082P03LogY
  have hBridge10 : (q11EdgeS000G000082P03LogY ^ 2) = N3.frac (12907015491401126609809) (972003899378234168804241) := hBridge9.trans hBridge8
  have hInt11 : (892631130406997546196304446719744335721995415003380615404632419801910921373384200359215688938561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (867640939462002665444521312815884145235149435972264575753333873521895179388851361663838881913717593368658407839885237201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27752577572025795360696329507226509212462881140761945764672404480524292798337509341623361 : Int) * (12907015491401126609809 : Int) * (867640939462002665444521312815884145235149435972264575753333873521895179388851361663838881913717593368658407839885237201 : Int) = (358202948648448406327031453305945869831896358352954927531174926994046222678731063455754330348051497410486148049 : Int) * 892631130406997546196304446719744335721995415003380615404632419801910921373384200359215688938561 * 972003899378234168804241 := rfl
  have hBridge15 : (q11EdgeS000G000082P03LogP4 * (q11EdgeS000G000082P03LogY ^ 2)) = N3.frac (358202948648448406327031453305945869831896358352954927531174926994046222678731063455754330348051497410486148049) (867640939462002665444521312815884145235149435972264575753333873521895179388851361663838881913717593368658407839885237201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (867640939462002665444521312815884145235149435972264575753333873521895179388851361663838881913717593368658407839885237201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (867640939462002665444521312815884145235149435972264575753333873521895179388851361663838881913717593368658407839885237201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (358202948648448406327031453305945869831896358352954927531174926994046222678731063455754330348051497410486148049 : Int) * 867640939462002665444521312815884145235149435972264575753333873521895179388851361663838881913717593368658407839885237201 = (358202948648448406327031453305945869831896358352954927531174926994046222678731063455754330348051497410486148049 : Int) * 867640939462002665444521312815884145235149435972264575753333873521895179388851361663838881913717593368658407839885237201 := rfl
  have hBridge19 : (q11EdgeS000G000082P03LogP4 * (q11EdgeS000G000082P03LogY ^ 2)) = q11EdgeS000G000082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P03LogY ^ 2) 4 q11EdgeS000G000082P03LogP4 q11EdgeS000G000082P03LogP5 q11EdgeS000G000082P03LogP4_exact hBridge19
theorem q11EdgeS000G000082P03LogP6_exact : (q11EdgeS000G000082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G000082P03LogP6 := by
  have hBridge1 : q11EdgeS000G000082P03LogP6 = N3.frac (4623331007271085827992196807662097536947280215195810690229230957260910137508082192676886816946696085148176038874576678072450629612641) (843350376417261002718408646817689412871798465610459415610521967733760221781476201403185964749392485481805184763427599445838723186760026819769441) := rfl
  have hBridge2 : q11EdgeS000G000082P03LogP5 = N3.frac (358202948648448406327031453305945869831896358352954927531174926994046222678731063455754330348051497410486148049) (867640939462002665444521312815884145235149435972264575753333873521895179388851361663838881913717593368658407839885237201) := rfl
  have hBridge3 : q11EdgeS000G000082P03LogY = N3.frac (-113609046697) (985902581079) := rfl
  have hInt4 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113609046697 : Int) * (-113609046697 : Int) * (972003899378234168804241 : Int) = (12907015491401126609809 : Int) * 985902581079 * 985902581079 := rfl
  have hBridge8 : (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) = N3.frac (12907015491401126609809) (972003899378234168804241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P03LogY ^ 2) = (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) := pow_two q11EdgeS000G000082P03LogY
  have hBridge10 : (q11EdgeS000G000082P03LogY ^ 2) = N3.frac (12907015491401126609809) (972003899378234168804241) := hBridge9.trans hBridge8
  have hInt11 : (867640939462002665444521312815884145235149435972264575753333873521895179388851361663838881913717593368658407839885237201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (843350376417261002718408646817689412871798465610459415610521967733760221781476201403185964749392485481805184763427599445838723186760026819769441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (358202948648448406327031453305945869831896358352954927531174926994046222678731063455754330348051497410486148049 : Int) * (12907015491401126609809 : Int) * (843350376417261002718408646817689412871798465610459415610521967733760221781476201403185964749392485481805184763427599445838723186760026819769441 : Int) = (4623331007271085827992196807662097536947280215195810690229230957260910137508082192676886816946696085148176038874576678072450629612641 : Int) * 867640939462002665444521312815884145235149435972264575753333873521895179388851361663838881913717593368658407839885237201 * 972003899378234168804241 := rfl
  have hBridge15 : (q11EdgeS000G000082P03LogP5 * (q11EdgeS000G000082P03LogY ^ 2)) = N3.frac (4623331007271085827992196807662097536947280215195810690229230957260910137508082192676886816946696085148176038874576678072450629612641) (843350376417261002718408646817689412871798465610459415610521967733760221781476201403185964749392485481805184763427599445838723186760026819769441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (843350376417261002718408646817689412871798465610459415610521967733760221781476201403185964749392485481805184763427599445838723186760026819769441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (843350376417261002718408646817689412871798465610459415610521967733760221781476201403185964749392485481805184763427599445838723186760026819769441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4623331007271085827992196807662097536947280215195810690229230957260910137508082192676886816946696085148176038874576678072450629612641 : Int) * 843350376417261002718408646817689412871798465610459415610521967733760221781476201403185964749392485481805184763427599445838723186760026819769441 = (4623331007271085827992196807662097536947280215195810690229230957260910137508082192676886816946696085148176038874576678072450629612641 : Int) * 843350376417261002718408646817689412871798465610459415610521967733760221781476201403185964749392485481805184763427599445838723186760026819769441 := rfl
  have hBridge19 : (q11EdgeS000G000082P03LogP5 * (q11EdgeS000G000082P03LogY ^ 2)) = q11EdgeS000G000082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P03LogY ^ 2) 5 q11EdgeS000G000082P03LogP5 q11EdgeS000G000082P03LogP6 q11EdgeS000G000082P03LogP5_exact hBridge19
def q11EdgeS000G000082P03LogPositive : QI := ⟨((1269714889683 : Rat) / 1099511627776), ((158714361211 : Rat) / 137438953472)⟩
theorem q11EdgeS000G000082P03LogPositive_exact : logPos q11EdgeS000G000082P03LogArgument q11EdgeS000G000082P03LogK = q11EdgeS000G000082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G000082P03LogArgument q11EdgeS000G000082P03LogK q11EdgeS000G000082P03LogDown q11EdgeS000G000082P03LogUp q11EdgeS000G000082P03LogY q11EdgeS000G000082P03LogH0 q11EdgeS000G000082P03LogP6 q11EdgeS000G000082P03LogPositive
    q11EdgeS000G000082P03LogDown_exact q11EdgeS000G000082P03LogUp_exact q11EdgeS000G000082P03LogY_exact q11EdgeS000G000082P03LogH0_exact q11EdgeS000G000082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P03LogDown = N3.frac (436146767191) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G000082P03LogUp = N3.frac (872293534383) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G000082P03LogY = N3.frac (-113609046697) (985902581079) := rfl
  have hBridge7 : q11EdgeS000G000082P03LogH0 = N3.frac (335532209112655263326669388691862204132703259273084714444224339864383618877169112280081357308150142748794366613747042201292) (334041761692871026196140705434115395915532532849321861665033541305929644064707774240577969536781273446933487018355816322385) := rfl
  have hBridge8 : q11EdgeS000G000082P03LogP6 = N3.frac (4623331007271085827992196807662097536947280215195810690229230957260910137508082192676886816946696085148176038874576678072450629612641) (843350376417261002718408646817689412871798465610459415610521967733760221781476201403185964749392485481805184763427599445838723186760026819769441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (436146767191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436146767190 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G000082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985902581079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985902581078 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-113609046697 : Int) * 1 < (0 : Int) * 985902581079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113609046696 rfl
  have hBridge16 : q11EdgeS000G000082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G000082P03LogY) = N3.frac (113609046697) (985902581079) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-113609046697) (985902581079))
  have hInt18 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (334041761692871026196140705434115395915532532849321861665033541305929644064707774240577969536781273446933487018355816322385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (329332635041177773200630544796150210014255498402940777610377952896623796450975167515663049263057691517204211989034739163051409065153415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-113609046697 : Int) * (335532209112655263326669388691862204132703259273084714444224339864383618877169112280081357308150142748794366613747042201292 : Int) * (329332635041177773200630544796150210014255498402940777610377952896623796450975167515663049263057691517204211989034739163051409065153415 : Int) = (-38119494413427220744942414145374216893201630967599979598530793429596757204138156384193799065380771786234995137071725479592212501732524 : Int) * 985902581079 * 334041761692871026196140705434115395915532532849321861665033541305929644064707774240577969536781273446933487018355816322385 := rfl
  have hBridge22 : (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogH0) = N3.frac (-38119494413427220744942414145374216893201630967599979598530793429596757204138156384193799065380771786234995137071725479592212501732524) (329332635041177773200630544796150210014255498402940777610377952896623796450975167515663049263057691517204211989034739163051409065153415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (329332635041177773200630544796150210014255498402940777610377952896623796450975167515663049263057691517204211989034739163051409065153415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (329332635041177773200630544796150210014255498402940777610377952896623796450975167515663049263057691517204211989034739163051409065153415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38119494413427220744942414145374216893201630967599979598530793429596757204138156384193799065380771786234995137071725479592212501732524 : Int) * (329332635041177773200630544796150210014255498402940777610377952896623796450975167515663049263057691517204211989034739163051409065153415 : Int) = (-76238988826854441489884828290748433786403261935199959197061586859193514408276312768387598130761543572469990274143450959184425003465048 : Int) * 1 * 329332635041177773200630544796150210014255498402940777610377952896623796450975167515663049263057691517204211989034739163051409065153415 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogH0)) = N3.frac (-76238988826854441489884828290748433786403261935199959197061586859193514408276312768387598130761543572469990274143450959184425003465048) (329332635041177773200630544796150210014255498402940777610377952896623796450975167515663049263057691517204211989034739163051409065153415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (843350376417261002718408646817689412871798465610459415610521967733760221781476201403185964749392485481805184763427599445838723186760026819769441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (831461312863723835267690720325031711705278192974063757229391592579144158940456862474213484180252760833718766550507754296597347255792514600993955825589006839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113609046697 : Int) * (4623331007271085827992196807662097536947280215195810690229230957260910137508082192676886816946696085148176038874576678072450629612641 : Int) * (831461312863723835267690720325031711705278192974063757229391592579144158940456862474213484180252760833718766550507754296597347255792514600993955825589006839 : Int) = (525252228300748836370260396873297566472012240795325065705024501457852751024876401042742585819080886497466219764878269145240179528889582390496777 : Int) * 985902581079 * 843350376417261002718408646817689412871798465610459415610521967733760221781476201403185964749392485481805184763427599445838723186760026819769441 := rfl
  have hBridge32 : ((-q11EdgeS000G000082P03LogY) * q11EdgeS000G000082P03LogP6) = N3.frac (525252228300748836370260396873297566472012240795325065705024501457852751024876401042742585819080886497466219764878269145240179528889582390496777) (831461312863723835267690720325031711705278192974063757229391592579144158940456862474213484180252760833718766550507754296597347255792514600993955825589006839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (985902581079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-113609046697 : Int) * (-113609046697 : Int) * (972003899378234168804241 : Int) = (12907015491401126609809 : Int) * 985902581079 * 985902581079 := rfl
  have hBridge37 : (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) = N3.frac (12907015491401126609809) (972003899378234168804241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G000082P03LogY ^ 2) = (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogY) := pow_two q11EdgeS000G000082P03LogY
  have hBridge39 : (q11EdgeS000G000082P03LogY ^ 2) = N3.frac (12907015491401126609809) (972003899378234168804241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 972003899378234168804241 - (12907015491401126609809 : Int) * 1) * (972003899378234168804241 : Int) = (959096883886833042194432 : Int) * 1 * 972003899378234168804241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G000082P03LogY ^ 2)) = N3.frac (959096883886833042194432) (972003899378234168804241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (831461312863723835267690720325031711705278192974063757229391592579144158940456862474213484180252760833718766550507754296597347255792514600993955825589006839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (972003899378234168804241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (820420529948657770267745381597940457098961020274176941524954596609377289374398297528516243876376954230350154226413216209148656946088316238681131918167113728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (959096883886833042194432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (525252228300748836370260396873297566472012240795325065705024501457852751024876401042742585819080886497466219764878269145240179528889582390496777 : Int) * 972003899378234168804241 * (820420529948657770267745381597940457098961020274176941524954596609377289374398297528516243876376954230350154226413216209148656946088316238681131918167113728 : Int) = (525252228300748836370260396873297566472012240795325065705024501457852751024876401042742585819080886497466219764878269145240179528889582390496777 : Int) * 831461312863723835267690720325031711705278192974063757229391592579144158940456862474213484180252760833718766550507754296597347255792514600993955825589006839 * (959096883886833042194432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G000082P03LogY) * q11EdgeS000G000082P03LogP6) / ((1 : Rat) - (q11EdgeS000G000082P03LogY ^ 2))) = N3.frac (525252228300748836370260396873297566472012240795325065705024501457852751024876401042742585819080886497466219764878269145240179528889582390496777) (820420529948657770267745381597940457098961020274176941524954596609377289374398297528516243876376954230350154226413216209148656946088316238681131918167113728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (820420529948657770267745381597940457098961020274176941524954596609377289374398297528516243876376954230350154226413216209148656946088316238681131918167113728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (410210264974328885133872690798970228549480510137088470762477298304688644687199148764258121938188477115175077113206608104574328473044158119340565959083556864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (525252228300748836370260396873297566472012240795325065705024501457852751024876401042742585819080886497466219764878269145240179528889582390496777 : Int) * (410210264974328885133872690798970228549480510137088470762477298304688644687199148764258121938188477115175077113206608104574328473044158119340565959083556864 : Int) = (525252228300748836370260396873297566472012240795325065705024501457852751024876401042742585819080886497466219764878269145240179528889582390496777 : Int) * 1 * 820420529948657770267745381597940457098961020274176941524954596609377289374398297528516243876376954230350154226413216209148656946088316238681131918167113728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G000082P03LogY) * q11EdgeS000G000082P03LogP6) / ((1 : Rat) - (q11EdgeS000G000082P03LogY ^ 2)))) = N3.frac (525252228300748836370260396873297566472012240795325065705024501457852751024876401042742585819080886497466219764878269145240179528889582390496777) (410210264974328885133872690798970228549480510137088470762477298304688644687199148764258121938188477115175077113206608104574328473044158119340565959083556864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G000082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G000082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G000082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G000082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((872293534383 : Int) * 549755813888 - (436146767191 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G000082P03LogUp - q11EdgeS000G000082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872293534382 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (436146767191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (872293534382 : Int) = (1 : Int) * 1099511627776 * (436146767191 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G000082P03LogUp - q11EdgeS000G000082P03LogDown) / q11EdgeS000G000082P03LogDown) = N3.frac (1) (872293534382) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (329332635041177773200630544796150210014255498402940777610377952896623796450975167515663049263057691517204211989034739163051409065153415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (410210264974328885133872690798970228549480510137088470762477298304688644687199148764258121938188477115175077113206608104574328473044158119340565959083556864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (157930952015116620776540985957603537991549996402779061243553759847305128204571672274239376946202563689342404688584544120261116462122000875946117894247169392640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76238988826854441489884828290748433786403261935199959197061586859193514408276312768387598130761543572469990274143450959184425003465048 : Int) * 410210264974328885133872690798970228549480510137088470762477298304688644687199148764258121938188477115175077113206608104574328473044158119340565959083556864 - (525252228300748836370260396873297566472012240795325065705024501457852751024876401042742585819080886497466219764878269145240179528889582390496777 : Int) * 329332635041177773200630544796150210014255498402940777610377952896623796450975167515663049263057691517204211989034739163051409065153415) * (157930952015116620776540985957603537991549996402779061243553759847305128204571672274239376946202563689342404688584544120261116462122000875946117894247169392640 : Int) = (-36560288307461810069296313079960339178878538177512330385857748366934965715602418051376013477117764888632627754161842833723817108853013798111272079615207365513 : Int) * 329332635041177773200630544796150210014255498402940777610377952896623796450975167515663049263057691517204211989034739163051409065153415 * 410210264974328885133872690798970228549480510137088470762477298304688644687199148764258121938188477115175077113206608104574328473044158119340565959083556864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P03LogY) * q11EdgeS000G000082P03LogP6) / ((1 : Rat) - (q11EdgeS000G000082P03LogY ^ 2))))) = N3.frac (-36560288307461810069296313079960339178878538177512330385857748366934965715602418051376013477117764888632627754161842833723817108853013798111272079615207365513) (157930952015116620776540985957603537991549996402779061243553759847305128204571672274239376946202563689342404688584544120261116462122000875946117894247169392640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G000082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (157930952015116620776540985957603537991549996402779061243553759847305128204571672274239376946202563689342404688584544120261116462122000875946117894247169392640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (15061469270240461423544024081955293463854789390828996776919723496180069752175490596221864409084564560827484577997641002679931303226661765665637769150464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-36560288307461810069296313079960339178878538177512330385857748366934965715602418051376013477117764888632627754161842833723817108853013798111272079615207365513 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 157930952015116620776540985957603537991549996402779061243553759847305128204571672274239376946202563689342404688584544120261116462122000875946117894247169392640) * (15061469270240461423544024081955293463854789390828996776919723496180069752175490596221864409084564560827484577997641002679931303226661765665637769150464000000000000000000000 : Int) = (17392969123591460002969073088266757111442382787958653018620885093650779764386957055130947636072258813512508597453635290201372007394491909080642996105604938821491337783473351 : Int) * 157930952015116620776540985957603537991549996402779061243553759847305128204571672274239376946202563689342404688584544120261116462122000875946117894247169392640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P03LogY) * q11EdgeS000G000082P03LogP6) / ((1 : Rat) - (q11EdgeS000G000082P03LogY ^ 2))))) + ((q11EdgeS000G000082P03LogK : Rat) * L2.lo)) = N3.frac (17392969123591460002969073088266757111442382787958653018620885093650779764386957055130947636072258813512508597453635290201372007394491909080642996105604938821491337783473351) (15061469270240461423544024081955293463854789390828996776919723496180069752175490596221864409084564560827484577997641002679931303226661765665637769150464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (329332635041177773200630544796150210014255498402940777610377952896623796450975167515663049263057691517204211989034739163051409065153415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (410210264974328885133872690798970228549480510137088470762477298304688644687199148764258121938188477115175077113206608104574328473044158119340565959083556864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (52643650671705540258846995319201179330516665467593020414517919949101709401523890758079792315400854563114134896194848040087038820707333625315372631415723130880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76238988826854441489884828290748433786403261935199959197061586859193514408276312768387598130761543572469990274143450959184425003465048 : Int) * 410210264974328885133872690798970228549480510137088470762477298304688644687199148764258121938188477115175077113206608104574328473044158119340565959083556864 + (525252228300748836370260396873297566472012240795325065705024501457852751024876401042742585819080886497466219764878269145240179528889582390496777 : Int) * 329332635041177773200630544796150210014255498402940777610377952896623796450975167515663049263057691517204211989034739163051409065153415) * (52643650671705540258846995319201179330516665467593020414517919949101709401523890758079792315400854563114134896194848040087038820707333625315372631415723130880 : Int) = (-12186762769019121951168245491985079557762033017109626986815116022114032283159957144362286216104951032517311823852931281501620280537059619958009033724841615741 : Int) * 329332635041177773200630544796150210014255498402940777610377952896623796450975167515663049263057691517204211989034739163051409065153415 * 410210264974328885133872690798970228549480510137088470762477298304688644687199148764258121938188477115175077113206608104574328473044158119340565959083556864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P03LogY) * q11EdgeS000G000082P03LogP6) / ((1 : Rat) - (q11EdgeS000G000082P03LogY ^ 2))))) = N3.frac (-12186762769019121951168245491985079557762033017109626986815116022114032283159957144362286216104951032517311823852931281501620280537059619958009033724841615741) (52643650671705540258846995319201179330516665467593020414517919949101709401523890758079792315400854563114134896194848040087038820707333625315372631415723130880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (52643650671705540258846995319201179330516665467593020414517919949101709401523890758079792315400854563114134896194848040087038820707333625315372631415723130880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872293534382 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (52643650671705540258846995319201179330516665467593020414517919949101709401523890758079792315400854563114134896194848040087038820707333625315372631415723130880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12186762769019121951168245491985079557762033017109626986815116022114032283159957144362286216104951032517311823852931281501620280537059619958009033724841615741 : Int) * 872293534382 + (1 : Int) * 52643650671705540258846995319201179330516665467593020414517919949101709401523890758079792315400854563114134896194848040087038820707333625315372631415723130880) * (52643650671705540258846995319201179330516665467593020414517919949101709401523890758079792315400854563114134896194848040087038820707333625315372631415723130880 : Int) = (-12186762768958771107562598040285076851138966216524463933612820091658079970076632230247201449735334206305451783915751603129509120417029914848609488097205739901 : Int) * 52643650671705540258846995319201179330516665467593020414517919949101709401523890758079792315400854563114134896194848040087038820707333625315372631415723130880 * 872293534382 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P03LogY) * q11EdgeS000G000082P03LogP6) / ((1 : Rat) - (q11EdgeS000G000082P03LogY ^ 2))))) + ((q11EdgeS000G000082P03LogUp - q11EdgeS000G000082P03LogDown) / q11EdgeS000G000082P03LogDown)) = N3.frac (-12186762768958771107562598040285076851138966216524463933612820091658079970076632230247201449735334206305451783915751603129509120417029914848609488097205739901) (52643650671705540258846995319201179330516665467593020414517919949101709401523890758079792315400854563114134896194848040087038820707333625315372631415723130880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G000082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (52643650671705540258846995319201179330516665467593020414517919949101709401523890758079792315400854563114134896194848040087038820707333625315372631415723130880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5020489756746820474514674693985097821284929796942998925639907832060023250725163532073954803028188186942494859332547000893310434408887255221879256383488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12186762768958771107562598040285076851138966216524463933612820091658079970076632230247201449735334206305451783915751603129509120417029914848609488097205739901 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 52643650671705540258846995319201179330516665467593020414517919949101709401523890758079792315400854563114134896194848040087038820707333625315372631415723130880) * (5020489756746820474514674693985097821284929796942998925639907832060023250725163532073954803028188186942494859332547000893310434408887255221879256383488000000000000000000000 : Int) = (5797656374549099107985730765315989587017466266712171908618180598079868454935639943782135800321641101539665009407756294641364831836572031096376067832061201440770888197101843 : Int) * 52643650671705540258846995319201179330516665467593020414517919949101709401523890758079792315400854563114134896194848040087038820707333625315372631415723130880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P03LogY) * q11EdgeS000G000082P03LogP6) / ((1 : Rat) - (q11EdgeS000G000082P03LogY ^ 2))))) + ((q11EdgeS000G000082P03LogUp - q11EdgeS000G000082P03LogDown) / q11EdgeS000G000082P03LogDown)) + ((q11EdgeS000G000082P03LogK : Rat) * L2.hi)) = N3.frac (5797656374549099107985730765315989587017466266712171908618180598079868454935639943782135800321641101539665009407756294641364831836572031096376067832061201440770888197101843) (5020489756746820474514674693985097821284929796942998925639907832060023250725163532073954803028188186942494859332547000893310434408887255221879256383488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (15061469270240461423544024081955293463854789390828996776919723496180069752175490596221864409084564560827484577997641002679931303226661765665637769150464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269714889683 : Int) * 15061469270240461423544024081955293463854789390828996776919723496180069752175490596221864409084564560827484577997641002679931303226661765665637769150464000000000000000000000 ≤ (17392969123591460002969073088266757111442382787958653018620885093650779764386957055130947636072258813512508597453635290201372007394491909080642996105604938821491337783473351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10492319798705668152336646714563275116865218164036128450682723946036714792187143397836668833139827976782711865962196644379241793220319180087696692539923898190635989127397376 rfl
  have hInt115 : (17392969123591460002969073088266757111442382787958653018620885093650779764386957055130947636072258813512508597453635290201372007394491909080642996105604938821491337783473351 : Int) * 1099511627776 < ((1269714889683 : Int)+1) * 15061469270240461423544024081955293463854789390828996776919723496180069752175490596221864409084564560827484577997641002679931303226661765665637769150464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4569149471534793271207377367392018346989571226792868326236999550143354959988347198385195575944736584044772712035444358300689510006342585577941076610540101809364010872602623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P03LogY) * q11EdgeS000G000082P03LogP6) / ((1 : Rat) - (q11EdgeS000G000082P03LogY ^ 2))))) + ((q11EdgeS000G000082P03LogK : Rat) * L2.lo))) = N3.frac (1269714889683) 1099511627776 := root129_rdn_cert (1269714889683 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5020489756746820474514674693985097821284929796942998925639907832060023250725163532073954803028188186942494859332547000893310434408887255221879256383488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269714889688 : Int)-1) * 5020489756746820474514674693985097821284929796942998925639907832060023250725163532073954803028188186942494859332547000893310434408887255221879256383488000000000000000000000 < (5797656374549099107985730765315989587017466266712171908618180598079868454935639943782135800321641101539665009407756294641364831836572031096376067832061201440770888197101843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3880075469347260417486991247141654134850708221281383393397641185083419021824454668772334578376380193682979553044963713183491202182305548885746509107979733868753322579591167 rfl
  have hInt119 : (5797656374549099107985730765315989587017466266712171908618180598079868454935639943782135800321641101539665009407756294641364831836572031096376067832061201440770888197101843 : Int) * 1099511627776 ≤ (1269714889688 : Int) * 5020489756746820474514674693985097821284929796942998925639907832060023250725163532073954803028188186942494859332547000893310434408887255221879256383488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1140414287399560057027683446843443686434221575661615532242266646976604228900708863301620224651807993259515306287583287709819232226581706336132747275508266131246677420408832 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P03LogY) * q11EdgeS000G000082P03LogP6) / ((1 : Rat) - (q11EdgeS000G000082P03LogY ^ 2))))) + ((q11EdgeS000G000082P03LogUp - q11EdgeS000G000082P03LogDown) / q11EdgeS000G000082P03LogDown)) + ((q11EdgeS000G000082P03LogK : Rat) * L2.hi))) = N3.frac (1269714889688) 1099511627776 := root129_rup_cert (1269714889688 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G000082P03LogPositive.lo = N3.frac (1269714889683) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G000082P03LogPositive.hi = N3.frac (158714361211) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269714889683 : Int) * 1099511627776 = (1269714889683 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P03LogY) * q11EdgeS000G000082P03LogP6) / ((1 : Rat) - (q11EdgeS000G000082P03LogY ^ 2))))) + ((q11EdgeS000G000082P03LogK : Rat) * L2.lo))) = q11EdgeS000G000082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269714889688 : Int) * 137438953472 = (158714361211 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G000082P03LogY * q11EdgeS000G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P03LogY) * q11EdgeS000G000082P03LogP6) / ((1 : Rat) - (q11EdgeS000G000082P03LogY ^ 2))))) + ((q11EdgeS000G000082P03LogUp - q11EdgeS000G000082P03LogDown) / q11EdgeS000G000082P03LogDown)) + ((q11EdgeS000G000082P03LogK : Rat) * L2.hi))) = q11EdgeS000G000082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G000082P03LogValue : QI := ⟨((1269714889683 : Rat) / 1099511627776), ((158714361211 : Rat) / 137438953472)⟩
theorem q11EdgeS000G000082P03LogValue_exact : logI q11EdgeS000G000082P03LogArgument = q11EdgeS000G000082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G000082P03LogArgument q11EdgeS000G000082P03LogK q11EdgeS000G000082P03LogPositive q11EdgeS000G000082P03LogValue q11EdgeS000G000082P03LogK_exact q11EdgeS000G000082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P03LogArgument = N3.frac (7933465812639494114770864816833119444161) (2500000735342129197796744914114376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2500000735342129197796744914114376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500000735342129197796744914114376562499 rfl
  have hInt7 : (0 : Int) * 2500000735342129197796744914114376562500 < (7933465812639494114770864816833119444161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7933465812639494114770864816833119444160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G000082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082P03LogPositive.lo = N3.frac (1269714889683) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G000082P03LogPositive.hi = N3.frac (158714361211) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G000082P03LogValue.lo = N3.frac (1269714889683) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G000082P03LogValue.hi = N3.frac (158714361211) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269714889683 : Int) * 1099511627776 = (1269714889683 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G000082P03LogPositive.lo = q11EdgeS000G000082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (158714361211 : Int) * 137438953472 = (158714361211 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G000082P03LogPositive.hi = q11EdgeS000G000082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G000082P03AtanMagnitude : Rat := ((89069994299628233631 : Rat) / 43910177500000000)
def q11EdgeS000G000082P03AtanReduced : Rat := ((43910177500000000 : Rat) / 89069994299628233631)
def q11EdgeS000G000082P03AtanRatio : Rat := ((43910177500000000 : Rat) / 89069994299628233631)
def q11EdgeS000G000082P03AtanDown : Rat := ((271021409 : Rat) / 549755813888)
def q11EdgeS000G000082P03AtanUp : Rat := ((542042819 : Rat) / 1099511627776)
def q11EdgeS000G000082P03AtanIndex : Nat := 0
theorem q11EdgeS000G000082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G000082P03AtanArgument = q11EdgeS000G000082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G000082P03AtanArgument = N3.frac (89069994299628233631) (43910177500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (43910177500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43910177499999999 rfl
  have hInt5 : (0 : Int) * 43910177500000000 ≤ (89069994299628233631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89069994299628233631 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G000082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G000082P03AtanMagnitude = N3.frac (89069994299628233631) (43910177500000000) := rfl
  have hInt8 : (43910177500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43910177500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89069994299628233631 : Int) * 43910177500000000 = (89069994299628233631 : Int) * 43910177500000000 := rfl
  have hBridge11 : q11EdgeS000G000082P03AtanArgument = q11EdgeS000G000082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G000082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G000082P03AtanMagnitude = q11EdgeS000G000082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G000082P03AtanMagnitude = N3.frac (89069994299628233631) (43910177500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (43910177500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43910177499999999 rfl
  have hInt5 : (1 : Int) * 43910177500000000 < (89069994299628233631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89026084122128233630 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G000082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (43910177500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89069994299628233631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89069994299628233631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 43910177500000000 * (89069994299628233631 : Int) = (43910177500000000 : Int) * 1 * (89069994299628233631 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G000082P03AtanMagnitude) = N3.frac (43910177500000000) (89069994299628233631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G000082P03AtanReduced = N3.frac (43910177500000000) (89069994299628233631) := rfl
  have hInt14 : (89069994299628233631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (89069994299628233631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (43910177500000000 : Int) * 89069994299628233631 = (43910177500000000 : Int) * 89069994299628233631 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G000082P03AtanMagnitude) = q11EdgeS000G000082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G000082P03AtanIndex_exact : atIdx q11EdgeS000G000082P03AtanReduced = q11EdgeS000G000082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G000082P03AtanReduced = N3.frac (43910177500000000) (89069994299628233631) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (89069994299628233631 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89069994299628233630 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (43910177500000000 : Int) * 8 < (1 : Int) * 89069994299628233631 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88718712879628233630 rfl
  have hBridge13 : q11EdgeS000G000082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G000082P03AtanIndex]
theorem q11EdgeS000G000082P03AtanRatio_exact : (q11EdgeS000G000082P03AtanReduced - (q11EdgeS000G000082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G000082P03AtanReduced * ((q11EdgeS000G000082P03AtanIndex : Rat) / 4)) = q11EdgeS000G000082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G000082P03AtanReduced = N3.frac (43910177500000000) (89069994299628233631) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G000082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G000082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G000082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G000082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (89069994299628233631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89069994299628233631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((43910177500000000 : Int) * 1 - (0 : Int) * 89069994299628233631) * (89069994299628233631 : Int) = (43910177500000000 : Int) * 89069994299628233631 * 1 := rfl
  have hBridge16 : (q11EdgeS000G000082P03AtanReduced - ((q11EdgeS000G000082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (43910177500000000) (89069994299628233631) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (89069994299628233631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43910177500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 89069994299628233631 * 1 := rfl
  have hBridge22 : (q11EdgeS000G000082P03AtanReduced * ((q11EdgeS000G000082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G000082P03AtanReduced * ((q11EdgeS000G000082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (89069994299628233631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89069994299628233631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (43910177500000000 : Int) * 1 * (89069994299628233631 : Int) = (43910177500000000 : Int) * 89069994299628233631 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082P03AtanReduced - ((q11EdgeS000G000082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082P03AtanReduced * ((q11EdgeS000G000082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (43910177500000000) (89069994299628233631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G000082P03AtanRatio = N3.frac (43910177500000000) (89069994299628233631) := rfl
  have hInt35 : (89069994299628233631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (89069994299628233631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (43910177500000000 : Int) * 89069994299628233631 = (43910177500000000 : Int) * 89069994299628233631 := rfl
  have hBridge38 : ((q11EdgeS000G000082P03AtanReduced - ((q11EdgeS000G000082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082P03AtanReduced * ((q11EdgeS000G000082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G000082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G000082P03AtanDown_exact : rdn q11EdgeS000G000082P03AtanRatio = q11EdgeS000G000082P03AtanDown := by
  have hBridge1 : q11EdgeS000G000082P03AtanRatio = N3.frac (43910177500000000) (89069994299628233631) := rfl
  have hInt2 : 0 < (89069994299628233631 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (542042818 : Int) * 89069994299628233631 ≤ (43910177500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29543666130290387842 rfl
  have hInt4 : (43910177500000000 : Int) * 1099511627776 < ((542042818 : Int)+1) * 89069994299628233631 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59526328169337845788 rfl
  have hBridge5 : (rdn q11EdgeS000G000082P03AtanRatio) = N3.frac (542042818) 1099511627776 := root129_rdn_cert (542042818 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082P03AtanDown = N3.frac (271021409) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (542042818 : Int) * 549755813888 = (271021409 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G000082P03AtanRatio) = q11EdgeS000G000082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G000082P03AtanUp_exact : rup q11EdgeS000G000082P03AtanRatio = q11EdgeS000G000082P03AtanUp := by
  have hBridge1 : q11EdgeS000G000082P03AtanRatio = N3.frac (43910177500000000) (89069994299628233631) := rfl
  have hInt2 : 0 < (89069994299628233631 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((542042819 : Int)-1) * 89069994299628233631 < (43910177500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29543666130290387841 rfl
  have hInt4 : (43910177500000000 : Int) * 1099511627776 ≤ (542042819 : Int) * 89069994299628233631 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59526328169337845789 rfl
  have hBridge5 : (rup q11EdgeS000G000082P03AtanRatio) = N3.frac (542042819) 1099511627776 := root129_rup_cert (542042819 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082P03AtanUp = N3.frac (542042819) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (542042819 : Int) * 1099511627776 = (542042819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G000082P03AtanRatio) = q11EdgeS000G000082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G000082P03AtanH0 : Rat := ((8737788186251797738202067970908736780426069339813334762280950526315594804989603436371185865124457326745822626924782755717 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G000082P03AtanH1 : Rat := ((9636971354452693939208689656102358261359061971215214053640054270048143503310679527880860303276603 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G000082P03AtanH2 : Rat := ((19131637552129376878824442517993978049284333023758629644185840938854464517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G000082P03AtanH3 : Rat := ((9043039671609370785911418542257519229089654911679 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G000082P03AtanH4 : Rat := ((3324545342866793003334455 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G000082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082P03AtanP1 : Rat := ((73452604136345281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G000082P03AtanP2 : Rat := ((5395285054410647883713483650968961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G000082P03AtanP3 : Rat := ((396297737304365429204564639172067560504712909823041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G000082P03AtanP4 : Rat := ((29109100818346907695080808405090738593577876386919124162914185419521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G000082P03AtanP5 : Rat := ((2138139259174999876286162452945856745680851281448241558523119855869074272594693630401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G000082P03AtanP6 : Rat := ((157051896592559830722243667643102705039776395334711437982812129870400910136634514641961116349934487681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G000082P03AtanH6_exact : hsum (-q11EdgeS000G000082P03AtanDown ^ 2) 6 0 = q11EdgeS000G000082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G000082P03AtanDown = N3.frac (271021409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (271021409 : Int) * (271021409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (73452604136345281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P03AtanDown ^ 2) = (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) := pow_two q11EdgeS000G000082P03AtanDown
  have hBridge8 : (q11EdgeS000G000082P03AtanDown ^ 2) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P03AtanDown ^ 2)) = N3.frac (-73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G000082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G000082P03AtanH5_exact : hsum (-q11EdgeS000G000082P03AtanDown ^ 2) 5 1 = q11EdgeS000G000082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G000082P03AtanDown = N3.frac (271021409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (271021409 : Int) * (271021409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (73452604136345281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P03AtanDown ^ 2) = (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) := pow_two q11EdgeS000G000082P03AtanDown
  have hBridge8 : (q11EdgeS000G000082P03AtanDown ^ 2) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P03AtanDown ^ 2)) = N3.frac (-73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-73452604136345281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P03AtanDown ^ 2)) * q11EdgeS000G000082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082P03AtanDown ^ 2)) * q11EdgeS000G000082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082P03AtanDown ^ 2)) * q11EdgeS000G000082P03AtanH6)) = q11EdgeS000G000082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P03AtanDown ^ 2) 5 0 q11EdgeS000G000082P03AtanH6 q11EdgeS000G000082P03AtanH5 q11EdgeS000G000082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b34425758a5c50c7 : q11EdgeS000G000082P03AtanH4 = N3.frac (3324545342866793003334455) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G000082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P03AtanH4_exact : hsum (-q11EdgeS000G000082P03AtanDown ^ 2) 4 2 = q11EdgeS000G000082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G000082P03AtanDown = N3.frac (271021409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (271021409 : Int) * (271021409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (73452604136345281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P03AtanDown ^ 2) = (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) := pow_two q11EdgeS000G000082P03AtanDown
  have hBridge8 : (q11EdgeS000G000082P03AtanDown ^ 2) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P03AtanDown ^ 2)) = N3.frac (-73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P03AtanH4 = N3.frac (3324545342866793003334455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b34425758a5c50c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-73452604136345281 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-73452604136345281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P03AtanDown ^ 2)) * q11EdgeS000G000082P03AtanH5) = N3.frac (-73452604136345281) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-73452604136345281 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324545342866793003334455 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082P03AtanDown ^ 2)) * q11EdgeS000G000082P03AtanH5)) = N3.frac (3324545342866793003334455) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324545342866793003334455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324545342866793003334455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082P03AtanDown ^ 2)) * q11EdgeS000G000082P03AtanH5)) = q11EdgeS000G000082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P03AtanDown ^ 2) 4 1 q11EdgeS000G000082P03AtanH5 q11EdgeS000G000082P03AtanH4 q11EdgeS000G000082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e14a8fcabee34560 : q11EdgeS000G000082P03AtanH3 = N3.frac (9043039671609370785911418542257519229089654911679) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G000082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P03AtanH3_exact : hsum (-q11EdgeS000G000082P03AtanDown ^ 2) 3 3 = q11EdgeS000G000082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G000082P03AtanDown = N3.frac (271021409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (271021409 : Int) * (271021409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (73452604136345281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P03AtanDown ^ 2) = (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) := pow_two q11EdgeS000G000082P03AtanDown
  have hBridge8 : (q11EdgeS000G000082P03AtanDown ^ 2) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P03AtanDown ^ 2)) = N3.frac (-73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P03AtanH3 = N3.frac (9043039671609370785911418542257519229089654911679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e14a8fcabee34560
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P03AtanH4 = N3.frac (3324545342866793003334455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b34425758a5c50c7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-73452604136345281 : Int) * (3324545342866793003334455 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-244196513002924840194310640279290203956855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P03AtanDown ^ 2)) * q11EdgeS000G000082P03AtanH4) = N3.frac (-244196513002924840194310640279290203956855) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-244196513002924840194310640279290203956855 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9043039671609370785911418542257519229089654911679 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082P03AtanDown ^ 2)) * q11EdgeS000G000082P03AtanH4)) = N3.frac (9043039671609370785911418542257519229089654911679) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9043039671609370785911418542257519229089654911679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9043039671609370785911418542257519229089654911679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082P03AtanDown ^ 2)) * q11EdgeS000G000082P03AtanH4)) = q11EdgeS000G000082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P03AtanDown ^ 2) 3 2 q11EdgeS000G000082P03AtanH4 q11EdgeS000G000082P03AtanH3 q11EdgeS000G000082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c15a4233b7f3bc60 : q11EdgeS000G000082P03AtanH2 = N3.frac (19131637552129376878824442517993978049284333023758629644185840938854464517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G000082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P03AtanH2_exact : hsum (-q11EdgeS000G000082P03AtanDown ^ 2) 2 4 = q11EdgeS000G000082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G000082P03AtanDown = N3.frac (271021409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (271021409 : Int) * (271021409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (73452604136345281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P03AtanDown ^ 2) = (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) := pow_two q11EdgeS000G000082P03AtanDown
  have hBridge8 : (q11EdgeS000G000082P03AtanDown ^ 2) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P03AtanDown ^ 2)) = N3.frac (-73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P03AtanH2 = N3.frac (19131637552129376878824442517993978049284333023758629644185840938854464517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c15a4233b7f3bc60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P03AtanH3 = N3.frac (9043039671609370785911418542257519229089654911679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e14a8fcabee34560
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-73452604136345281 : Int) * (9043039671609370785911418542257519229089654911679 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-664234813187988940146447587300982028209419536377344935241903436799 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P03AtanDown ^ 2)) * q11EdgeS000G000082P03AtanH3) = N3.frac (-664234813187988940146447587300982028209419536377344935241903436799) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-664234813187988940146447587300982028209419536377344935241903436799 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131637552129376878824442517993978049284333023758629644185840938854464517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082P03AtanDown ^ 2)) * q11EdgeS000G000082P03AtanH3)) = N3.frac (19131637552129376878824442517993978049284333023758629644185840938854464517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131637552129376878824442517993978049284333023758629644185840938854464517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131637552129376878824442517993978049284333023758629644185840938854464517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082P03AtanDown ^ 2)) * q11EdgeS000G000082P03AtanH3)) = q11EdgeS000G000082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P03AtanDown ^ 2) 2 3 q11EdgeS000G000082P03AtanH3 q11EdgeS000G000082P03AtanH2 q11EdgeS000G000082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_72deec0b5cf37b49 : q11EdgeS000G000082P03AtanH1 = N3.frac (9636971354452693939208689656102358261359061971215214053640054270048143503310679527880860303276603) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G000082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P03AtanH1_exact : hsum (-q11EdgeS000G000082P03AtanDown ^ 2) 1 5 = q11EdgeS000G000082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G000082P03AtanDown = N3.frac (271021409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (271021409 : Int) * (271021409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (73452604136345281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P03AtanDown ^ 2) = (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) := pow_two q11EdgeS000G000082P03AtanDown
  have hBridge8 : (q11EdgeS000G000082P03AtanDown ^ 2) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P03AtanDown ^ 2)) = N3.frac (-73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P03AtanH1 = N3.frac (9636971354452693939208689656102358261359061971215214053640054270048143503310679527880860303276603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_72deec0b5cf37b49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P03AtanH2 = N3.frac (19131637552129376878824442517993978049284333023758629644185840938854464517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c15a4233b7f3bc60
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-73452604136345281 : Int) * (19131637552129376878824442517993978049284333023758629644185840938854464517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1405268599596596974682279800693196108823011090435769449858993511900113694828668050674894277 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P03AtanDown ^ 2)) * q11EdgeS000G000082P03AtanH2) = N3.frac (-1405268599596596974682279800693196108823011090435769449858993511900113694828668050674894277) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1405268599596596974682279800693196108823011090435769449858993511900113694828668050674894277 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636971354452693939208689656102358261359061971215214053640054270048143503310679527880860303276603 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082P03AtanDown ^ 2)) * q11EdgeS000G000082P03AtanH2)) = N3.frac (9636971354452693939208689656102358261359061971215214053640054270048143503310679527880860303276603) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636971354452693939208689656102358261359061971215214053640054270048143503310679527880860303276603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636971354452693939208689656102358261359061971215214053640054270048143503310679527880860303276603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082P03AtanDown ^ 2)) * q11EdgeS000G000082P03AtanH2)) = q11EdgeS000G000082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P03AtanDown ^ 2) 1 4 q11EdgeS000G000082P03AtanH2 q11EdgeS000G000082P03AtanH1 q11EdgeS000G000082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ef3ccd725bb58e4e : q11EdgeS000G000082P03AtanH0 = N3.frac (8737788186251797738202067970908736780426069339813334762280950526315594804989603436371185865124457326745822626924782755717) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G000082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P03AtanH0_exact : hsum (-q11EdgeS000G000082P03AtanDown ^ 2) 0 6 = q11EdgeS000G000082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G000082P03AtanDown = N3.frac (271021409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (271021409 : Int) * (271021409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (73452604136345281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P03AtanDown ^ 2) = (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) := pow_two q11EdgeS000G000082P03AtanDown
  have hBridge8 : (q11EdgeS000G000082P03AtanDown ^ 2) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P03AtanDown ^ 2)) = N3.frac (-73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P03AtanH0 = N3.frac (8737788186251797738202067970908736780426069339813334762280950526315594804989603436371185865124457326745822626924782755717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ef3ccd725bb58e4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P03AtanH1 = N3.frac (9636971354452693939208689656102358261359061971215214053640054270048143503310679527880860303276603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_72deec0b5cf37b49
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-73452604136345281 : Int) * (9636971354452693939208689656102358261359061971215214053640054270048143503310679527880860303276603 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-707860641971912931961699111016988413640805082690803263019009936455057617988816041819558821565759455196205656760443 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P03AtanDown ^ 2)) * q11EdgeS000G000082P03AtanH1) = N3.frac (-707860641971912931961699111016988413640805082690803263019009936455057617988816041819558821565759455196205656760443) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-707860641971912931961699111016988413640805082690803263019009936455057617988816041819558821565759455196205656760443 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737788186251797738202067970908736780426069339813334762280950526315594804989603436371185865124457326745822626924782755717 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082P03AtanDown ^ 2)) * q11EdgeS000G000082P03AtanH1)) = N3.frac (8737788186251797738202067970908736780426069339813334762280950526315594804989603436371185865124457326745822626924782755717) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737788186251797738202067970908736780426069339813334762280950526315594804989603436371185865124457326745822626924782755717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737788186251797738202067970908736780426069339813334762280950526315594804989603436371185865124457326745822626924782755717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082P03AtanDown ^ 2)) * q11EdgeS000G000082P03AtanH1)) = q11EdgeS000G000082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P03AtanDown ^ 2) 0 5 q11EdgeS000G000082P03AtanH1 q11EdgeS000G000082P03AtanH0 q11EdgeS000G000082P03AtanH1_exact hBridge33
theorem q11EdgeS000G000082P03AtanP0_exact : (q11EdgeS000G000082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G000082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G000082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a79d012bdc9b3314 : q11EdgeS000G000082P03AtanP1 = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G000082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P03AtanP1_exact : (q11EdgeS000G000082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G000082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G000082P03AtanP1 = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a79d012bdc9b3314
  have hBridge2 : q11EdgeS000G000082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082P03AtanDown = N3.frac (271021409) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (271021409 : Int) * (271021409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (73452604136345281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P03AtanDown ^ 2) = (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) := pow_two q11EdgeS000G000082P03AtanDown
  have hBridge10 : (q11EdgeS000G000082P03AtanDown ^ 2) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (73452604136345281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (73452604136345281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P03AtanP0 * (q11EdgeS000G000082P03AtanDown ^ 2)) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73452604136345281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (73452604136345281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P03AtanP0 * (q11EdgeS000G000082P03AtanDown ^ 2)) = q11EdgeS000G000082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P03AtanDown ^ 2) 0 q11EdgeS000G000082P03AtanP0 q11EdgeS000G000082P03AtanP1 q11EdgeS000G000082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_02ac1fd2ea34624f : q11EdgeS000G000082P03AtanP2 = N3.frac (5395285054410647883713483650968961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G000082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P03AtanP2_exact : (q11EdgeS000G000082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G000082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G000082P03AtanP2 = N3.frac (5395285054410647883713483650968961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_02ac1fd2ea34624f
  have hBridge2 : q11EdgeS000G000082P03AtanP1 = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a79d012bdc9b3314
  have hBridge3 : q11EdgeS000G000082P03AtanDown = N3.frac (271021409) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (271021409 : Int) * (271021409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (73452604136345281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P03AtanDown ^ 2) = (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) := pow_two q11EdgeS000G000082P03AtanDown
  have hBridge10 : (q11EdgeS000G000082P03AtanDown ^ 2) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73452604136345281 : Int) * (73452604136345281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5395285054410647883713483650968961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P03AtanP1 * (q11EdgeS000G000082P03AtanDown ^ 2)) = N3.frac (5395285054410647883713483650968961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5395285054410647883713483650968961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5395285054410647883713483650968961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P03AtanP1 * (q11EdgeS000G000082P03AtanDown ^ 2)) = q11EdgeS000G000082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P03AtanDown ^ 2) 1 q11EdgeS000G000082P03AtanP1 q11EdgeS000G000082P03AtanP2 q11EdgeS000G000082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_84a375e273ad0696 : q11EdgeS000G000082P03AtanP3 = N3.frac (396297737304365429204564639172067560504712909823041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G000082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P03AtanP3_exact : (q11EdgeS000G000082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G000082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G000082P03AtanP3 = N3.frac (396297737304365429204564639172067560504712909823041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84a375e273ad0696
  have hBridge2 : q11EdgeS000G000082P03AtanP2 = N3.frac (5395285054410647883713483650968961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_02ac1fd2ea34624f
  have hBridge3 : q11EdgeS000G000082P03AtanDown = N3.frac (271021409) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (271021409 : Int) * (271021409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (73452604136345281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P03AtanDown ^ 2) = (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) := pow_two q11EdgeS000G000082P03AtanDown
  have hBridge10 : (q11EdgeS000G000082P03AtanDown ^ 2) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5395285054410647883713483650968961 : Int) * (73452604136345281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (396297737304365429204564639172067560504712909823041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P03AtanP2 * (q11EdgeS000G000082P03AtanDown ^ 2)) = N3.frac (396297737304365429204564639172067560504712909823041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (396297737304365429204564639172067560504712909823041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (396297737304365429204564639172067560504712909823041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P03AtanP2 * (q11EdgeS000G000082P03AtanDown ^ 2)) = q11EdgeS000G000082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P03AtanDown ^ 2) 2 q11EdgeS000G000082P03AtanP2 q11EdgeS000G000082P03AtanP3 q11EdgeS000G000082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4f75cdb896fa4323 : q11EdgeS000G000082P03AtanP4 = N3.frac (29109100818346907695080808405090738593577876386919124162914185419521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G000082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P03AtanP4_exact : (q11EdgeS000G000082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G000082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G000082P03AtanP4 = N3.frac (29109100818346907695080808405090738593577876386919124162914185419521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4f75cdb896fa4323
  have hBridge2 : q11EdgeS000G000082P03AtanP3 = N3.frac (396297737304365429204564639172067560504712909823041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84a375e273ad0696
  have hBridge3 : q11EdgeS000G000082P03AtanDown = N3.frac (271021409) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (271021409 : Int) * (271021409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (73452604136345281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P03AtanDown ^ 2) = (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) := pow_two q11EdgeS000G000082P03AtanDown
  have hBridge10 : (q11EdgeS000G000082P03AtanDown ^ 2) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (396297737304365429204564639172067560504712909823041 : Int) * (73452604136345281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (29109100818346907695080808405090738593577876386919124162914185419521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P03AtanP3 * (q11EdgeS000G000082P03AtanDown ^ 2)) = N3.frac (29109100818346907695080808405090738593577876386919124162914185419521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29109100818346907695080808405090738593577876386919124162914185419521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (29109100818346907695080808405090738593577876386919124162914185419521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P03AtanP3 * (q11EdgeS000G000082P03AtanDown ^ 2)) = q11EdgeS000G000082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P03AtanDown ^ 2) 3 q11EdgeS000G000082P03AtanP3 q11EdgeS000G000082P03AtanP4 q11EdgeS000G000082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7cabd8e2faf2181c : q11EdgeS000G000082P03AtanP5 = N3.frac (2138139259174999876286162452945856745680851281448241558523119855869074272594693630401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G000082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P03AtanP5_exact : (q11EdgeS000G000082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G000082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G000082P03AtanP5 = N3.frac (2138139259174999876286162452945856745680851281448241558523119855869074272594693630401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7cabd8e2faf2181c
  have hBridge2 : q11EdgeS000G000082P03AtanP4 = N3.frac (29109100818346907695080808405090738593577876386919124162914185419521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4f75cdb896fa4323
  have hBridge3 : q11EdgeS000G000082P03AtanDown = N3.frac (271021409) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (271021409 : Int) * (271021409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (73452604136345281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P03AtanDown ^ 2) = (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) := pow_two q11EdgeS000G000082P03AtanDown
  have hBridge10 : (q11EdgeS000G000082P03AtanDown ^ 2) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29109100818346907695080808405090738593577876386919124162914185419521 : Int) * (73452604136345281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2138139259174999876286162452945856745680851281448241558523119855869074272594693630401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P03AtanP4 * (q11EdgeS000G000082P03AtanDown ^ 2)) = N3.frac (2138139259174999876286162452945856745680851281448241558523119855869074272594693630401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2138139259174999876286162452945856745680851281448241558523119855869074272594693630401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2138139259174999876286162452945856745680851281448241558523119855869074272594693630401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P03AtanP4 * (q11EdgeS000G000082P03AtanDown ^ 2)) = q11EdgeS000G000082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P03AtanDown ^ 2) 4 q11EdgeS000G000082P03AtanP4 q11EdgeS000G000082P03AtanP5 q11EdgeS000G000082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ed0943df4dd2d1f7 : q11EdgeS000G000082P03AtanP6 = N3.frac (157051896592559830722243667643102705039776395334711437982812129870400910136634514641961116349934487681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G000082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P03AtanP6_exact : (q11EdgeS000G000082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G000082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G000082P03AtanP6 = N3.frac (157051896592559830722243667643102705039776395334711437982812129870400910136634514641961116349934487681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ed0943df4dd2d1f7
  have hBridge2 : q11EdgeS000G000082P03AtanP5 = N3.frac (2138139259174999876286162452945856745680851281448241558523119855869074272594693630401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7cabd8e2faf2181c
  have hBridge3 : q11EdgeS000G000082P03AtanDown = N3.frac (271021409) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (271021409 : Int) * (271021409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (73452604136345281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P03AtanDown ^ 2) = (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanDown) := pow_two q11EdgeS000G000082P03AtanDown
  have hBridge10 : (q11EdgeS000G000082P03AtanDown ^ 2) = N3.frac (73452604136345281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2138139259174999876286162452945856745680851281448241558523119855869074272594693630401 : Int) * (73452604136345281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (157051896592559830722243667643102705039776395334711437982812129870400910136634514641961116349934487681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P03AtanP5 * (q11EdgeS000G000082P03AtanDown ^ 2)) = N3.frac (157051896592559830722243667643102705039776395334711437982812129870400910136634514641961116349934487681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157051896592559830722243667643102705039776395334711437982812129870400910136634514641961116349934487681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (157051896592559830722243667643102705039776395334711437982812129870400910136634514641961116349934487681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P03AtanP5 * (q11EdgeS000G000082P03AtanDown ^ 2)) = q11EdgeS000G000082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P03AtanDown ^ 2) 5 q11EdgeS000G000082P03AtanP5 q11EdgeS000G000082P03AtanP6 q11EdgeS000G000082P03AtanP5_exact hBridge19
def q11EdgeS000G000082P03AtanSeries : QI := ⟨((9304394707747745599975052619991351657723158039807435315605957007671075070070742844207316007703390551419694857672298496951891603359925465693895401268430231 : Rat) / (45045 * 2 ^ 507)), ((9304394724913170825681091445990380858899377845564609299523643246360831379272722728380056832317677344457590890257955270015347789729704004269205030618937961 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G000082P03AtanShifted : QI := ⟨((9304394707747745599975052619991351657723158039807435315605957007671075070070742844207316007703390551419694857672298496951891603359925465693895401268430231 : Rat) / (45045 * 2 ^ 507)), ((9304394724913170825681091445990380858899377845564609299523643246360831379272722728380056832317677344457590890257955270015347789729704004269205030618937961 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G000082P03AtanPositive : QI := ⟨((565285740236368616095346808475908654098716251830812480636536364267246038932364375927174292683096659327668929031124000655652581176733539163910362684288181124547208733694971 : Rat) / (859165191650390625 * 2 ^ 507)), ((565285740236696020600505689891903590544780484903811684593585558917050269861019197133777201061972494147478970704216474306370029186715579231844128707444548017347650427118597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G000082P03AtanValue : QI := ⟨((1726566783403 : Rat) / 1099511627776), ((1726566783405 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_74803d93ce9e5627 : q11EdgeS000G000082P03AtanSeries.lo = N3.frac (9304394707747745599975052619991351657723158039807435315605957007671075070070742844207316007703390551419694857672298496951891603359925465693895401268430231) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a642aa1ecef6b7b : q11EdgeS000G000082P03AtanSeries.hi = N3.frac (9304394724913170825681091445990380858899377845564609299523643246360831379272722728380056832317677344457590890257955270015347789729704004269205030618937961) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P03AtanSeries_exact : atser q11EdgeS000G000082P03AtanRatio = q11EdgeS000G000082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G000082P03AtanRatio q11EdgeS000G000082P03AtanDown q11EdgeS000G000082P03AtanUp q11EdgeS000G000082P03AtanH0 q11EdgeS000G000082P03AtanP6 q11EdgeS000G000082P03AtanSeries
    q11EdgeS000G000082P03AtanDown_exact q11EdgeS000G000082P03AtanUp_exact q11EdgeS000G000082P03AtanH0_exact q11EdgeS000G000082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P03AtanDown = N3.frac (271021409) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G000082P03AtanUp = N3.frac (542042819) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G000082P03AtanH0 = N3.frac (8737788186251797738202067970908736780426069339813334762280950526315594804989603436371185865124457326745822626924782755717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ef3ccd725bb58e4e
  have hBridge7 : q11EdgeS000G000082P03AtanP6 = N3.frac (157051896592559830722243667643102705039776395334711437982812129870400910136634514641961116349934487681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ed0943df4dd2d1f7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (271021409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271021409 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G000082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (271021409 : Int) * (8737788186251797738202067970908736780426069339813334762280950526315594804989603436371185865124457326745822626924782755717 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (2368127665781516651790537588189456852641196932807909784262063265501344082721362553676560640166914385055026233213235959473324145253 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanH0) = N3.frac (2368127665781516651790537588189456852641196932807909784262063265501344082721362553676560640166914385055026233213235959473324145253) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (271021409 : Int) * (157051896592559830722243667643102705039776395334711437982812129870400910136634514641961116349934487681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (42564426300637864239143966445961404251591599708554520530517861219767042060113068676295432276372181908997762529 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanP6) = N3.frac (42564426300637864239143966445961404251591599708554520530517861219767042060113068676295432276372181908997762529) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (42564426300637864239143966445961404251591599708554520530517861219767042060113068676295432276372181908997762529 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (42564426300637864239143966445961404251591599708554520530517861219767042060113068676295432276372181908997762529 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanP6) / (13 : Rat)) = N3.frac (42564426300637864239143966445961404251591599708554520530517861219767042060113068676295432276372181908997762529) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((2368127665781516651790537588189456852641196932807909784262063265501344082721362553676560640166914385055026233213235959473324145253 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (42564426300637864239143966445961404251591599708554520530517861219767042060113068676295432276372181908997762529 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (9304394707747745599975052619991351657723158039807435315605957007671075070070742844207316007703390551419694857672298496951891603359925465693895401268430231 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanH0) - ((q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanP6) / (13 : Rat))) = N3.frac (9304394707747745599975052619991351657723158039807435315605957007671075070070742844207316007703390551419694857672298496951891603359925465693895401268430231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((2368127665781516651790537588189456852641196932807909784262063265501344082721362553676560640166914385055026233213235959473324145253 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (42564426300637864239143966445961404251591599708554520530517861219767042060113068676295432276372181908997762529 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (9304394707747745599975052619991351657723453011281698736005134275358545582602206373993296290530667040197947843273775080517818330705600724914524755762756201 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanH0) + ((q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanP6) / (13 : Rat))) = N3.frac (9304394707747745599975052619991351657723453011281698736005134275358545582602206373993296290530667040197947843273775080517818330705600724914524755762756201) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((542042819 : Int) * 549755813888 - (271021409 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G000082P03AtanUp - q11EdgeS000G000082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9304394707747745599975052619991351657723453011281698736005134275358545582602206373993296290530667040197947843273775080517818330705600724914524755762756201 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (9304394724913170825681091445990380858899377845564609299523643246360831379272722728380056832317677344457590890257955270015347789729704004269205030618937961 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanH0) + ((q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G000082P03AtanUp - q11EdgeS000G000082P03AtanDown)) = N3.frac (9304394724913170825681091445990380858899377845564609299523643246360831379272722728380056832317677344457590890257955270015347789729704004269205030618937961) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G000082P03AtanSeries.lo = N3.frac (9304394707747745599975052619991351657723158039807435315605957007671075070070742844207316007703390551419694857672298496951891603359925465693895401268430231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74803d93ce9e5627
  have hBridge52 : q11EdgeS000G000082P03AtanSeries.hi = N3.frac (9304394724913170825681091445990380858899377845564609299523643246360831379272722728380056832317677344457590890257955270015347789729704004269205030618937961) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a642aa1ecef6b7b
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9304394707747745599975052619991351657723158039807435315605957007671075070070742844207316007703390551419694857672298496951891603359925465693895401268430231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (9304394707747745599975052619991351657723158039807435315605957007671075070070742844207316007703390551419694857672298496951891603359925465693895401268430231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanH0) - ((q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanP6) / (13 : Rat))) = q11EdgeS000G000082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9304394724913170825681091445990380858899377845564609299523643246360831379272722728380056832317677344457590890257955270015347789729704004269205030618937961 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (9304394724913170825681091445990380858899377845564609299523643246360831379272722728380056832317677344457590890257955270015347789729704004269205030618937961 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanH0) + ((q11EdgeS000G000082P03AtanDown * q11EdgeS000G000082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G000082P03AtanUp - q11EdgeS000G000082P03AtanDown)) = q11EdgeS000G000082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_88fba946cee447d2 : q11EdgeS000G000082P03AtanShifted.lo = N3.frac (9304394707747745599975052619991351657723158039807435315605957007671075070070742844207316007703390551419694857672298496951891603359925465693895401268430231) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2152240c58349ba : q11EdgeS000G000082P03AtanShifted.hi = N3.frac (9304394724913170825681091445990380858899377845564609299523643246360831379272722728380056832317677344457590890257955270015347789729704004269205030618937961) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P03AtanShifted_exact : atanS q11EdgeS000G000082P03AtanReduced = q11EdgeS000G000082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G000082P03AtanReduced q11EdgeS000G000082P03AtanRatio q11EdgeS000G000082P03AtanIndex q11EdgeS000G000082P03AtanSeries q11EdgeS000G000082P03AtanShifted
    q11EdgeS000G000082P03AtanIndex_exact q11EdgeS000G000082P03AtanRatio_exact q11EdgeS000G000082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P03AtanSeries.lo = N3.frac (9304394707747745599975052619991351657723158039807435315605957007671075070070742844207316007703390551419694857672298496951891603359925465693895401268430231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74803d93ce9e5627
  have hBridge5 : q11EdgeS000G000082P03AtanSeries.hi = N3.frac (9304394724913170825681091445990380858899377845564609299523643246360831379272722728380056832317677344457590890257955270015347789729704004269205030618937961) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a642aa1ecef6b7b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (9304394707747745599975052619991351657723158039807435315605957007671075070070742844207316007703390551419694857672298496951891603359925465693895401268430231 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (9304394707747745599975052619991351657723158039807435315605957007671075070070742844207316007703390551419694857672298496951891603359925465693895401268430231 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G000082P03AtanSeries.lo) = N3.frac (9304394707747745599975052619991351657723158039807435315605957007671075070070742844207316007703390551419694857672298496951891603359925465693895401268430231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (9304394724913170825681091445990380858899377845564609299523643246360831379272722728380056832317677344457590890257955270015347789729704004269205030618937961 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (9304394724913170825681091445990380858899377845564609299523643246360831379272722728380056832317677344457590890257955270015347789729704004269205030618937961 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G000082P03AtanSeries.hi) = N3.frac (9304394724913170825681091445990380858899377845564609299523643246360831379272722728380056832317677344457590890257955270015347789729704004269205030618937961) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G000082P03AtanShifted.lo = N3.frac (9304394707747745599975052619991351657723158039807435315605957007671075070070742844207316007703390551419694857672298496951891603359925465693895401268430231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88fba946cee447d2
  have hBridge17 : q11EdgeS000G000082P03AtanShifted.hi = N3.frac (9304394724913170825681091445990380858899377845564609299523643246360831379272722728380056832317677344457590890257955270015347789729704004269205030618937961) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2152240c58349ba
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (9304394707747745599975052619991351657723158039807435315605957007671075070070742844207316007703390551419694857672298496951891603359925465693895401268430231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (9304394707747745599975052619991351657723158039807435315605957007671075070070742844207316007703390551419694857672298496951891603359925465693895401268430231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G000082P03AtanSeries.lo) = q11EdgeS000G000082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (9304394724913170825681091445990380858899377845564609299523643246360831379272722728380056832317677344457590890257955270015347789729704004269205030618937961 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (9304394724913170825681091445990380858899377845564609299523643246360831379272722728380056832317677344457590890257955270015347789729704004269205030618937961 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G000082P03AtanSeries.hi) = q11EdgeS000G000082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G000082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e564538b495613ef : q11EdgeS000G000082P03AtanPositive.lo = N3.frac (565285740236368616095346808475908654098716251830812480636536364267246038932364375927174292683096659327668929031124000655652581176733539163910362684288181124547208733694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab532b75188bbfb8 : q11EdgeS000G000082P03AtanPositive.hi = N3.frac (565285740236696020600505689891903590544780484903811684593585558917050269861019197133777201061972494147478970704216474306370029186715579231844128707444548017347650427118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P03AtanPositive_exact : atanP q11EdgeS000G000082P03AtanMagnitude = q11EdgeS000G000082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G000082P03AtanMagnitude q11EdgeS000G000082P03AtanReduced q11EdgeS000G000082P03AtanShifted q11EdgeS000G000082P03AtanPositive
    q11EdgeS000G000082P03AtanReduced_exact q11EdgeS000G000082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P03AtanMagnitude = N3.frac (89069994299628233631) (43910177500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (43910177500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43910177499999999 rfl
  have hInt7 : (1 : Int) * 43910177500000000 < (89069994299628233631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89026084122128233630 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G000082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G000082P03AtanShifted.lo = N3.frac (9304394707747745599975052619991351657723158039807435315605957007671075070070742844207316007703390551419694857672298496951891603359925465693895401268430231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88fba946cee447d2
  have hBridge24 : q11EdgeS000G000082P03AtanShifted.hi = N3.frac (9304394724913170825681091445990380858899377845564609299523643246360831379272722728380056832317677344457590890257955270015347789729704004269205030618937961) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2152240c58349ba
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (9304394724913170825681091445990380858899377845564609299523643246360831379272722728380056832317677344457590890257955270015347789729704004269205030618937961 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (565285740236368616095346808475908654098716251830812480636536364267246038932364375927174292683096659327668929031124000655652581176733539163910362684288181124547208733694971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082P03AtanShifted.hi) = N3.frac (565285740236368616095346808475908654098716251830812480636536364267246038932364375927174292683096659327668929031124000655652581176733539163910362684288181124547208733694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (9304394707747745599975052619991351657723158039807435315605957007671075070070742844207316007703390551419694857672298496951891603359925465693895401268430231 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (565285740236696020600505689891903590544780484903811684593585558917050269861019197133777201061972494147478970704216474306370029186715579231844128707444548017347650427118597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082P03AtanShifted.lo) = N3.frac (565285740236696020600505689891903590544780484903811684593585558917050269861019197133777201061972494147478970704216474306370029186715579231844128707444548017347650427118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G000082P03AtanPositive.lo = N3.frac (565285740236368616095346808475908654098716251830812480636536364267246038932364375927174292683096659327668929031124000655652581176733539163910362684288181124547208733694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e564538b495613ef
  have hBridge46 : q11EdgeS000G000082P03AtanPositive.hi = N3.frac (565285740236696020600505689891903590544780484903811684593585558917050269861019197133777201061972494147478970704216474306370029186715579231844128707444548017347650427118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab532b75188bbfb8
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (565285740236368616095346808475908654098716251830812480636536364267246038932364375927174292683096659327668929031124000655652581176733539163910362684288181124547208733694971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (565285740236368616095346808475908654098716251830812480636536364267246038932364375927174292683096659327668929031124000655652581176733539163910362684288181124547208733694971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082P03AtanShifted.hi) = q11EdgeS000G000082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (565285740236696020600505689891903590544780484903811684593585558917050269861019197133777201061972494147478970704216474306370029186715579231844128707444548017347650427118597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (565285740236696020600505689891903590544780484903811684593585558917050269861019197133777201061972494147478970704216474306370029186715579231844128707444548017347650427118597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082P03AtanShifted.lo) = q11EdgeS000G000082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G000082P03AtanValue_exact : atanI q11EdgeS000G000082P03AtanArgument = q11EdgeS000G000082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G000082P03AtanArgument q11EdgeS000G000082P03AtanMagnitude q11EdgeS000G000082P03AtanPositive q11EdgeS000G000082P03AtanValue
    q11EdgeS000G000082P03AtanMagnitude_exact q11EdgeS000G000082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P03AtanArgument = N3.frac (89069994299628233631) (43910177500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (43910177500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43910177499999999 rfl
  have hInt7 : (0 : Int) * 43910177500000000 ≤ (89069994299628233631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89069994299628233631 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G000082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082P03AtanPositive.lo = N3.frac (565285740236368616095346808475908654098716251830812480636536364267246038932364375927174292683096659327668929031124000655652581176733539163910362684288181124547208733694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e564538b495613ef
  have hBridge10 : q11EdgeS000G000082P03AtanPositive.hi = N3.frac (565285740236696020600505689891903590544780484903811684593585558917050269861019197133777201061972494147478970704216474306370029186715579231844128707444548017347650427118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab532b75188bbfb8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1726566783403 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (565285740236368616095346808475908654098716251830812480636536364267246038932364375927174292683096659327668929031124000655652581176733539163910362684288181124547208733694971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 262818739822411044025469873877919460028196746508563822184495410870804081399260369019467466424896858972006691742099335111835509271171029972840323747114065742201263275114496 rfl
  have hInt13 : (565285740236368616095346808475908654098716251830812480636536364267246038932364375927174292683096659327668929031124000655652581176733539163910362684288181124547208733694971 : Int) * 1099511627776 < ((1726566783403 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 97166318606987663334745286995125471152463998032475859071058445759787585737088667417829655911090330380682982785551893888677653133881234504911589156361134257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G000082P03AtanPositive.lo) = N3.frac (1726566783403) 1099511627776 := root129_rdn_cert (1726566783403 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1726566783405 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (565285740236696020600505689891903590544780484903811684593585558917050269861019197133777201061972494147478970704216474306370029186715579231844128707444548017347650427118597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 262818741801449831869203087390627863593945379134904540045061782337279001165119523495728819809148240711617180689178637811327118485227466569667482524927807210190240871350271 rfl
  have hInt17 : (565285740236696020600505689891903590544780484903811684593585558917050269861019197133777201061972494147478970704216474306370029186715579231844128707444548017347650427118597 : Int) * 1099511627776 ≤ (1726566783405 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 97166316627948875491012073482417067586715365406135141210492074293312665971229512941568302526838948641072493838472591189186043919824797908084430378547392789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G000082P03AtanPositive.hi) = N3.frac (1726566783405) 1099511627776 := root129_rup_cert (1726566783405 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G000082P03AtanValue.lo = N3.frac (1726566783403) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G000082P03AtanValue.hi = N3.frac (1726566783405) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726566783403 : Int) * 1099511627776 = (1726566783403 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G000082P03AtanPositive.lo) = q11EdgeS000G000082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726566783405 : Int) * 1099511627776 = (1726566783405 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G000082P03AtanPositive.hi) = q11EdgeS000G000082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G000082P03 : EV := ⟨⟨((-826218509917 : Rat) / 1099511627776), ((-826218509911 : Rat) / 1099511627776)⟩, ⟨((1269714889683 : Rat) / 2199023255552), ((158714361211 : Rat) / 274877906944)⟩, ⟨((1726566783403 : Rat) / 1099511627776), ((1726566783405 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G000082P03AtU_exact : edge q11EdgeS000G000082P03U q11EdgeS000G000082Y = q11EdgeS000G000082P03 := by
  refine q11Edge082_exact q11EdgeS000G000082P03U q11EdgeS000G000082Y q11EdgeS000G000082P03LogArgument q11EdgeS000G000082P03AtanArgument q11EdgeS000G000082P03LogValue q11EdgeS000G000082P03AtanValue q11EdgeS000G000082P03
    q11EdgeS000G000082P03LogArgument_exact q11EdgeS000G000082P03AtanArgument_exact q11EdgeS000G000082P03LogValue_exact q11EdgeS000G000082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P03U = N3.frac (89069994299628233631) (50000007353420751250) := rfl
  have hBridge5 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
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
  have hInt17 : 0 < (50000007353420751250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50000007353420751249 rfl
  have hInt18 : (0 : Int) * 50000007353420751250 ≤ (89069994299628233631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89069994299628233631 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G000082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40000005882736601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000005882736600 rfl
  have hInt22 : (0 : Int) * 40000005882736601 ≤ (35128142000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35128142000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G000082P03LogValue.lo = N3.frac (1269714889683) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G000082P03LogValue.hi = N3.frac (158714361211) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1269714889683 : Int) * (2199023255552 : Int) = (1269714889683 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P03LogValue.lo) = N3.frac (1269714889683) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (158714361211 : Int) * (274877906944 : Int) = (158714361211 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P03LogValue.hi) = N3.frac (158714361211) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G000082P03AtanValue.lo = N3.frac (1726566783403) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G000082P03AtanValue.hi = N3.frac (1726566783405) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1269714889683 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929308365869 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P03LogValue.lo) - (1 : Rat)) = N3.frac (-929308365869) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50000007353420751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8457782995995633835185274880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (89069994299628233631 : Int) * (-929308365869 : Int) * (8457782995995633835185274880000 : Int) = (-6367191603888358380756889103103 : Int) * 50000007353420751250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P03LogValue.lo) - (1 : Rat))) = N3.frac (-6367191603888358380756889103103) (8457782995995633835185274880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35128142000000 : Int) * (1726566783403 : Int) * (343597434212322624554401792 : Int) = (473836587030186150203125 : Int) * 40000005882736601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G000082Y * q11EdgeS000G000082P03AtanValue.lo) = N3.frac (473836587030186150203125) (343597434212322624554401792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8457782995995633835185274880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (109951178947943239857408573440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6367191603888358380756889103103 : Int) * 343597434212322624554401792 + (473836587030186150203125 : Int) * 8457782995995633835185274880000) * (109951178947943239857408573440000 : Int) = (-82621863142698999381774558340339 : Int) * 8457782995995633835185274880000 * 343597434212322624554401792 := rfl
  have hBridge57 : ((q11EdgeS000G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P03AtanValue.lo)) = N3.frac (-82621863142698999381774558340339) (109951178947943239857408573440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((158714361211 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-116163545733 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P03LogValue.hi) - (1 : Rat)) = N3.frac (-116163545733) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50000007353420751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13743897368492904982176071680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (89069994299628233631 : Int) * (-116163545733 : Int) * (13743897368492904982176071680000 : Int) = (-10346686356262913622292677146523 : Int) * 50000007353420751250 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P03LogValue.hi) - (1 : Rat))) = N3.frac (-10346686356262913622292677146523) (13743897368492904982176071680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35128142000000 : Int) * (1726566783405 : Int) * (343597434212322624554401792 : Int) = (473836587030735027421875 : Int) * 40000005882736601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G000082Y * q11EdgeS000G000082P03AtanValue.hi) = N3.frac (473836587030735027421875) (343597434212322624554401792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13743897368492904982176071680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13743897368492904982176071680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10346686356262913622292677146523 : Int) * 343597434212322624554401792 + (473836587030735027421875 : Int) * 13743897368492904982176071680000) * (13743897368492904982176071680000 : Int) = (-10327732892781684221195802146523 : Int) * 13743897368492904982176071680000 * 343597434212322624554401792 := rfl
  have hBridge77 : ((q11EdgeS000G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P03AtanValue.hi)) = N3.frac (-10327732892781684221195802146523) (13743897368492904982176071680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (109951178947943239857408573440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-826218509917 : Int) * 109951178947943239857408573440000 ≤ (-82621863142698999381774558340339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72207566620072792407851910823936 rfl
  have hInt80 : (-82621863142698999381774558340339 : Int) * 1099511627776 < ((-826218509917 : Int)+1) * 109951178947943239857408573440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37743612327870447449556662616063 rfl
  have hBridge81 : (rdn ((q11EdgeS000G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P03AtanValue.lo))) = N3.frac (-826218509917) 1099511627776 := root129_rdn_cert (-826218509917 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13743897368492904982176071680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-826218509911 : Int)-1) * 13743897368492904982176071680000 < (-10327732892781684221195802146523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539032871903603329763903537151 rfl
  have hInt84 : (-10327732892781684221195802146523 : Int) * 1099511627776 ≤ (-826218509911 : Int) * 13743897368492904982176071680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12204864496589301652412168142848 rfl
  have hBridge85 : (rup ((q11EdgeS000G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P03AtanValue.hi))) = N3.frac (-826218509911) 1099511627776 := root129_rup_cert (-826218509911 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G000082P03.g.lo = N3.frac (-826218509917) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-826218509917 : Int) * 1099511627776 = (-826218509917 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P03AtanValue.lo))) = q11EdgeS000G000082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G000082P03.g.hi = N3.frac (-826218509911) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-826218509911 : Int) * 1099511627776 = (-826218509911 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P03AtanValue.hi))) = q11EdgeS000G000082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G000082P03.l.lo = N3.frac (1269714889683) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1269714889683 : Int) * 2199023255552 = (1269714889683 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P03LogValue.lo) = q11EdgeS000G000082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G000082P03.l.hi = N3.frac (158714361211) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (158714361211 : Int) * 274877906944 = (158714361211 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P03LogValue.hi) = q11EdgeS000G000082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G000082P03.a.lo = N3.frac (1726566783403) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1726566783403 : Int) * 1099511627776 = (1726566783403 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G000082P03AtanValue.lo = q11EdgeS000G000082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G000082P03.a.hi = N3.frac (1726566783405) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1726566783405 : Int) * 1099511627776 = (1726566783405 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G000082P03AtanValue.hi = q11EdgeS000G000082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G000082P03_exact : edge (q11EdgeS000G000082X - pinnedEdge 3) q11EdgeS000G000082Y = q11EdgeS000G000082P03 := by
  rw [q11EdgeS000G000082P03U_exact]
  exact q11EdgeS000G000082P03AtU_exact

end Li2Lean.P0.Q11Data
end
