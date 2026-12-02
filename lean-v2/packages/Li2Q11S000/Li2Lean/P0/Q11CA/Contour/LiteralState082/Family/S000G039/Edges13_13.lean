/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G039.Coordinates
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
def q11EdgeS000G039082F04U : Rat := ((34551974647959391881301 : Rat) / 5004592084224422245000)
def q11EdgeS000G039082F04LogArgument : Rat := ((1193959358817635006003442503533400272073452601 : Rat) / 25045941929481746637651382504050840025000000)
def q11EdgeS000G039082F04AtanArgument : Rat := ((34551974647959391881301 : Rat) / 346996749850000000000)
theorem q11EdgeS000G039082F04U_exact : q11EdgeS000G039082X + frequencyEdge 4 = q11EdgeS000G039082F04U := by
  have hBridge1 : q11EdgeS000G039082X = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031310268949491778801 : Int) * 2 + (9 : Int) * 5004592084224422245000) * (5004592084224422245000 : Int) = (34551974647959391881301 : Int) * 5004592084224422245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G039082X + frequencyEdge 4) = N3.frac (34551974647959391881301) (5004592084224422245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G039082F04U = N3.frac (34551974647959391881301) (5004592084224422245000) := rfl
  have hInt9 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34551974647959391881301 : Int) * 5004592084224422245000 = (34551974647959391881301 : Int) * 5004592084224422245000 := rfl
  have hBridge12 : (q11EdgeS000G039082X + frequencyEdge 4) = q11EdgeS000G039082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G039082F04LogArgument_exact : q11EdgeS000G039082F04U ^ 2 + q11EdgeS000G039082Y ^ 2 = q11EdgeS000G039082F04LogArgument := by
  have hBridge1 : q11EdgeS000G039082F04U = N3.frac (34551974647959391881301) (5004592084224422245000) := rfl
  have hInt2 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34551974647959391881301 : Int) * (34551974647959391881301 : Int) * (25045941929481746637651382504050840025000000 : Int) = (1193838952073228542528420003533400272073452601 : Int) * 5004592084224422245000 * 5004592084224422245000 := rfl
  have hBridge6 : (q11EdgeS000G039082F04U * q11EdgeS000G039082F04U) = N3.frac (1193838952073228542528420003533400272073452601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F04U ^ 2) = (q11EdgeS000G039082F04U * q11EdgeS000G039082F04U) := pow_two q11EdgeS000G039082F04U
  have hBridge8 : (q11EdgeS000G039082F04U ^ 2) = N3.frac (1193838952073228542528420003533400272073452601) (25045941929481746637651382504050840025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt10 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69399349970000000 : Int) * (69399349970000000 : Int) * (1001837677179269865506055300162033601 : Int) = (4816269776258539000900000000000000 : Int) * 1000918416844884449 * 1000918416844884449 := rfl
  have hBridge14 : (q11EdgeS000G039082Y * q11EdgeS000G039082Y) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G039082Y ^ 2) = (q11EdgeS000G039082Y * q11EdgeS000G039082Y) := pow_two q11EdgeS000G039082Y
  have hBridge16 : (q11EdgeS000G039082Y ^ 2) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := hBridge15.trans hBridge14
  have hInt17 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1193838952073228542528420003533400272073452601 : Int) * 1001837677179269865506055300162033601 + (4816269776258539000900000000000000 : Int) * 25045941929481746637651382504050840025000000) * (25045941929481746637651382504050840025000000 : Int) = (1193959358817635006003442503533400272073452601 : Int) * 25045941929481746637651382504050840025000000 * 1001837677179269865506055300162033601 := rfl
  have hBridge21 : ((q11EdgeS000G039082F04U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = N3.frac (1193959358817635006003442503533400272073452601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G039082F04LogArgument = N3.frac (1193959358817635006003442503533400272073452601) (25045941929481746637651382504050840025000000) := rfl
  have hInt23 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1193959358817635006003442503533400272073452601 : Int) * 25045941929481746637651382504050840025000000 = (1193959358817635006003442503533400272073452601 : Int) * 25045941929481746637651382504050840025000000 := rfl
  have hBridge26 : ((q11EdgeS000G039082F04U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = q11EdgeS000G039082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G039082F04AtanArgument_exact : q11EdgeS000G039082F04U / q11EdgeS000G039082Y = q11EdgeS000G039082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G039082F04U = N3.frac (34551974647959391881301) (5004592084224422245000) := rfl
  have hBridge2 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69399349970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34551974647959391881301 : Int) * 1000918416844884449 * (346996749850000000000 : Int) = (34551974647959391881301 : Int) * 5004592084224422245000 * (69399349970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G039082F04U / q11EdgeS000G039082Y) = N3.frac (34551974647959391881301) (346996749850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G039082F04AtanArgument = N3.frac (34551974647959391881301) (346996749850000000000) := rfl
  have hInt10 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34551974647959391881301 : Int) * 346996749850000000000 = (34551974647959391881301 : Int) * 346996749850000000000 := rfl
  have hBridge13 : (q11EdgeS000G039082F04U / q11EdgeS000G039082Y) = q11EdgeS000G039082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G039082F04LogK : Int := 6
def q11EdgeS000G039082F04LogDown : Rat := ((12796525115 : Rat) / 17179869184)
def q11EdgeS000G039082F04LogUp : Rat := ((818977607361 : Rat) / 1099511627776)
def q11EdgeS000G039082F04LogY : Rat := ((-4383344069 : Rat) / 29976394299)
theorem q11EdgeS000G039082F04LogK_exact : logRed q11EdgeS000G039082F04LogArgument = q11EdgeS000G039082F04LogK := by
  have hBridge1 : q11EdgeS000G039082F04LogArgument = N3.frac (1193959358817635006003442503533400272073452601) (25045941929481746637651382504050840025000000) := rfl
  have hInt2 : (25045941929481746637651382504050840025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11317275112443841414042221274164882802692599 : Int) * 1193959358817635006003442503533400272073452601 + (539503228701122616255366577857717181861269968 : Int) * 25045941929481746637651382504050840025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G039082F04LogArgument.num = (1193959358817635006003442503533400272073452601 : Int) ∧ q11EdgeS000G039082F04LogArgument.den = (25045941929481746637651382504050840025000000 : Nat) := N3.canonical hInt2 (-11317275112443841414042221274164882802692599) (539503228701122616255366577857717181861269968) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1193959358817635006003442503533400272073452601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1193959358817635006003442503533400272073452601 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1193959358817635006003442503533400272073452601 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25045941929481746637651382504050840025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25045941929481746637651382504050840025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25045941929481746637651382504050840025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (801470141743415892404844240129626880800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1193959358817635006003442503533400272073452601 : Int) * 1 * (801470141743415892404844240129626880800000000 : Int) = (1193959358817635006003442503533400272073452601 : Int) * 25045941929481746637651382504050840025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G039082F04LogArgument / pow2z (5 : Int)) = N3.frac (1193959358817635006003442503533400272073452601) (801470141743415892404844240129626880800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (801470141743415892404844240129626880800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 801470141743415892404844240129626880799999999 rfl
  have hInt41 : (4 : Int) * 801470141743415892404844240129626880800000000 < (1193959358817635006003442503533400272073452601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375997509479241448390950550081693293020357802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G039082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G039082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G039082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1193959358817635006003442503533400272073452601 : Int) - (Nat.log2 25045941929481746637651382504050840025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G039082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G039082F04LogDown_exact : rdn (q11EdgeS000G039082F04LogArgument / pow2z q11EdgeS000G039082F04LogK) = q11EdgeS000G039082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G039082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G039082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F04LogArgument = N3.frac (1193959358817635006003442503533400272073452601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1602940283486831784809688480259253761600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1193959358817635006003442503533400272073452601 : Int) * 1 * (1602940283486831784809688480259253761600000000 : Int) = (1193959358817635006003442503533400272073452601 : Int) * 25045941929481746637651382504050840025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F04LogArgument / pow2z q11EdgeS000G039082F04LogK) = N3.frac (1193959358817635006003442503533400272073452601) (1602940283486831784809688480259253761600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1602940283486831784809688480259253761600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818977607360 : Int) * 1602940283486831784809688480259253761600000000 ≤ (1193959358817635006003442503533400272073452601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 961510995247534809955326557395298585891045376 rfl
  have hInt18 : (1193959358817635006003442503533400272073452601 : Int) * 1099511627776 < ((818977607360 : Int)+1) * 1602940283486831784809688480259253761600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641429288239296974854361922863955175708954623 rfl
  have hBridge19 : (rdn (q11EdgeS000G039082F04LogArgument / pow2z q11EdgeS000G039082F04LogK)) = N3.frac (818977607360) 1099511627776 := root129_rdn_cert (818977607360 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082F04LogDown = N3.frac (12796525115) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818977607360 : Int) * 17179869184 = (12796525115 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G039082F04LogArgument / pow2z q11EdgeS000G039082F04LogK)) = q11EdgeS000G039082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082F04LogUp_exact : rup (q11EdgeS000G039082F04LogArgument / pow2z q11EdgeS000G039082F04LogK) = q11EdgeS000G039082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G039082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G039082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F04LogArgument = N3.frac (1193959358817635006003442503533400272073452601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1602940283486831784809688480259253761600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1193959358817635006003442503533400272073452601 : Int) * 1 * (1602940283486831784809688480259253761600000000 : Int) = (1193959358817635006003442503533400272073452601 : Int) * 25045941929481746637651382504050840025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F04LogArgument / pow2z q11EdgeS000G039082F04LogK) = N3.frac (1193959358817635006003442503533400272073452601) (1602940283486831784809688480259253761600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1602940283486831784809688480259253761600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818977607361 : Int)-1) * 1602940283486831784809688480259253761600000000 < (1193959358817635006003442503533400272073452601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 961510995247534809955326557395298585891045375 rfl
  have hInt18 : (1193959358817635006003442503533400272073452601 : Int) * 1099511627776 ≤ (818977607361 : Int) * 1602940283486831784809688480259253761600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 641429288239296974854361922863955175708954624 rfl
  have hBridge19 : (rup (q11EdgeS000G039082F04LogArgument / pow2z q11EdgeS000G039082F04LogK)) = N3.frac (818977607361) 1099511627776 := root129_rup_cert (818977607361 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082F04LogUp = N3.frac (818977607361) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818977607361 : Int) * 1099511627776 = (818977607361 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G039082F04LogArgument / pow2z q11EdgeS000G039082F04LogK)) = q11EdgeS000G039082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082F04LogY_exact : logCoordinate q11EdgeS000G039082F04LogDown = q11EdgeS000G039082F04LogY := by
  have hBridge1 : q11EdgeS000G039082F04LogDown = N3.frac (12796525115) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12796525115 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-4383344069 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS000G039082F04LogDown - (1 : Rat)) = N3.frac (-4383344069) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((12796525115 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (29976394299 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS000G039082F04LogDown + (1 : Rat)) = N3.frac (29976394299) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4383344069 : Int) * 17179869184 * (29976394299 : Int) = (-4383344069 : Int) * 17179869184 * (29976394299 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G039082F04LogDown - (1 : Rat)) / (q11EdgeS000G039082F04LogDown + (1 : Rat))) = N3.frac (-4383344069) (29976394299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G039082F04LogDown = ((q11EdgeS000G039082F04LogDown - (1 : Rat)) / (q11EdgeS000G039082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G039082F04LogDown = N3.frac (-4383344069) (29976394299) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G039082F04LogY = N3.frac (-4383344069) (29976394299) := rfl
  have hInt23 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4383344069 : Int) * 29976394299 = (-4383344069 : Int) * 29976394299 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G039082F04LogDown = q11EdgeS000G039082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G039082F04LogH0 : Rat := ((75728238362141239316102006649325289643894074114739113108764397281231369007814615273676151941225154376928484 : Rat) / 75185380438118485529202520458761518447663049157623668182828323253228223275509741946557187866304691123731795)
def q11EdgeS000G039082F04LogH1 : Rat := ((28253682337813467170851342454492917875159311096940932078023970740338432509309100171449 : Rat) / 83670933863408764840455171838220541612181610469294766185134797762885378965750075918795)
def q11EdgeS000G039082F04LogH2 : Rat := ((18912075818433413444869291580238172229243118131298885977422355744 : Rat) / 93114181677074443422122518098565656145778132120345701770586305795)
def q11EdgeS000G039082F04LogH3 : Rat := ((3010762157509286016884457693168703867577197 : Rat) / 20724642188278305540789306391687060634978559)
def q11EdgeS000G039082F04LogH4 : Rat := ((372494433848350148380 : Rat) / 3294808788953438905137)
def q11EdgeS000G039082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082F04LogP1 : Rat := ((19213705227237476761 : Rat) / 898584215169119701401)
def q11EdgeS000G039082F04LogP2 : Rat := ((369166468559172738497289854706015051121 : Rat) / 807453591751102813277505443831963401362801)
def q11EdgeS000G039082F04LogP3 : Rat := ((7093055706676176861684522885476868338037974971024464499081 : Rat) / 725565052029151507185370270897914203733336094444252221588984201)
def q11EdgeS000G039082F04LogP4 : Rat := ((136283881508450674058538397946664013072824463258608638481986505077388243356641 : Rat) / 651981302831756609146403936401718506068947614046452723520530891658847108824026565601)
def q11EdgeS000G039082F04LogP5 : Rat := ((2618518326527131615587347180811712838328626541945194260604915342782198642961329421234321872519801 : Rat) / 585860107310014172954824834743596247644127655773690920905155765609570570977997989193952113243932658107001)
def q11EdgeS000G039082F04LogP6 : Rat := ((50311439258011478730530370797716101385699384648411712597274837476031071985101523121827826913042859515017284249844561 : Rat) / 526444644726065333654512918857777106380340216721671192669759205268144619730650225103062038900149937164849708203223231027608401)
theorem q11EdgeS000G039082F04LogH6_exact : hsum (q11EdgeS000G039082F04LogY ^ 2) 6 0 = q11EdgeS000G039082F04LogH6 := by
  have hBridge1 : q11EdgeS000G039082F04LogY = N3.frac (-4383344069) (29976394299) := rfl
  have hInt2 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4383344069 : Int) * (-4383344069 : Int) * (898584215169119701401 : Int) = (19213705227237476761 : Int) * 29976394299 * 29976394299 := rfl
  have hBridge6 : (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) = N3.frac (19213705227237476761) (898584215169119701401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F04LogY ^ 2) = (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) := pow_two q11EdgeS000G039082F04LogY
  have hBridge8 : (q11EdgeS000G039082F04LogY ^ 2) = N3.frac (19213705227237476761) (898584215169119701401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G039082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G039082F04LogH5_exact : hsum (q11EdgeS000G039082F04LogY ^ 2) 5 1 = q11EdgeS000G039082F04LogH5 := by
  have hBridge1 : q11EdgeS000G039082F04LogY = N3.frac (-4383344069) (29976394299) := rfl
  have hInt2 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4383344069 : Int) * (-4383344069 : Int) * (898584215169119701401 : Int) = (19213705227237476761 : Int) * 29976394299 * 29976394299 := rfl
  have hBridge6 : (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) = N3.frac (19213705227237476761) (898584215169119701401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F04LogY ^ 2) = (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) := pow_two q11EdgeS000G039082F04LogY
  have hBridge8 : (q11EdgeS000G039082F04LogY ^ 2) = N3.frac (19213705227237476761) (898584215169119701401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19213705227237476761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 898584215169119701401 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G039082F04LogY ^ 2) * q11EdgeS000G039082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082F04LogY ^ 2) * q11EdgeS000G039082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082F04LogY ^ 2) * q11EdgeS000G039082F04LogH6)) = q11EdgeS000G039082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F04LogY ^ 2) 5 0 q11EdgeS000G039082F04LogH6 q11EdgeS000G039082F04LogH5 q11EdgeS000G039082F04LogH6_exact hBridge32
theorem q11EdgeS000G039082F04LogH4_exact : hsum (q11EdgeS000G039082F04LogY ^ 2) 4 2 = q11EdgeS000G039082F04LogH4 := by
  have hBridge1 : q11EdgeS000G039082F04LogY = N3.frac (-4383344069) (29976394299) := rfl
  have hInt2 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4383344069 : Int) * (-4383344069 : Int) * (898584215169119701401 : Int) = (19213705227237476761 : Int) * 29976394299 * 29976394299 := rfl
  have hBridge6 : (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) = N3.frac (19213705227237476761) (898584215169119701401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F04LogY ^ 2) = (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) := pow_two q11EdgeS000G039082F04LogY
  have hBridge8 : (q11EdgeS000G039082F04LogY ^ 2) = N3.frac (19213705227237476761) (898584215169119701401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F04LogH4 = N3.frac (372494433848350148380) (3294808788953438905137) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9884426366860316715411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19213705227237476761 : Int) * (1 : Int) * (9884426366860316715411 : Int) = (19213705227237476761 : Int) * 898584215169119701401 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G039082F04LogY ^ 2) * q11EdgeS000G039082F04LogH5) = N3.frac (19213705227237476761) (9884426366860316715411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9884426366860316715411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3294808788953438905137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9884426366860316715411 + (19213705227237476761 : Int) * 9) * (3294808788953438905137 : Int) = (372494433848350148380 : Int) * 9 * 9884426366860316715411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082F04LogY ^ 2) * q11EdgeS000G039082F04LogH5)) = N3.frac (372494433848350148380) (3294808788953438905137) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3294808788953438905137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3294808788953438905137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (372494433848350148380 : Int) * 3294808788953438905137 = (372494433848350148380 : Int) * 3294808788953438905137 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082F04LogY ^ 2) * q11EdgeS000G039082F04LogH5)) = q11EdgeS000G039082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F04LogY ^ 2) 4 1 q11EdgeS000G039082F04LogH5 q11EdgeS000G039082F04LogH4 q11EdgeS000G039082F04LogH5_exact hBridge32
theorem q11EdgeS000G039082F04LogH3_exact : hsum (q11EdgeS000G039082F04LogY ^ 2) 3 3 = q11EdgeS000G039082F04LogH3 := by
  have hBridge1 : q11EdgeS000G039082F04LogY = N3.frac (-4383344069) (29976394299) := rfl
  have hInt2 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4383344069 : Int) * (-4383344069 : Int) * (898584215169119701401 : Int) = (19213705227237476761 : Int) * 29976394299 * 29976394299 := rfl
  have hBridge6 : (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) = N3.frac (19213705227237476761) (898584215169119701401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F04LogY ^ 2) = (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) := pow_two q11EdgeS000G039082F04LogY
  have hBridge8 : (q11EdgeS000G039082F04LogY ^ 2) = N3.frac (19213705227237476761) (898584215169119701401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F04LogH3 = N3.frac (3010762157509286016884457693168703867577197) (20724642188278305540789306391687060634978559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F04LogH4 = N3.frac (372494433848350148380) (3294808788953438905137) := rfl
  have hInt19 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3294808788953438905137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2960663169754043648684186627383865804996937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19213705227237476761 : Int) * (372494433848350148380 : Int) * (2960663169754043648684186627383865804996937 : Int) = (7156998250748909742895866540691151797180 : Int) * 898584215169119701401 * 3294808788953438905137 := rfl
  have hBridge23 : ((q11EdgeS000G039082F04LogY ^ 2) * q11EdgeS000G039082F04LogH4) = N3.frac (7156998250748909742895866540691151797180) (2960663169754043648684186627383865804996937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2960663169754043648684186627383865804996937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20724642188278305540789306391687060634978559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2960663169754043648684186627383865804996937 + (7156998250748909742895866540691151797180 : Int) * 7) * (20724642188278305540789306391687060634978559 : Int) = (3010762157509286016884457693168703867577197 : Int) * 7 * 2960663169754043648684186627383865804996937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082F04LogY ^ 2) * q11EdgeS000G039082F04LogH4)) = N3.frac (3010762157509286016884457693168703867577197) (20724642188278305540789306391687060634978559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20724642188278305540789306391687060634978559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20724642188278305540789306391687060634978559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3010762157509286016884457693168703867577197 : Int) * 20724642188278305540789306391687060634978559 = (3010762157509286016884457693168703867577197 : Int) * 20724642188278305540789306391687060634978559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082F04LogY ^ 2) * q11EdgeS000G039082F04LogH4)) = q11EdgeS000G039082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F04LogY ^ 2) 3 2 q11EdgeS000G039082F04LogH4 q11EdgeS000G039082F04LogH3 q11EdgeS000G039082F04LogH4_exact hBridge32
theorem q11EdgeS000G039082F04LogH2_exact : hsum (q11EdgeS000G039082F04LogY ^ 2) 2 4 = q11EdgeS000G039082F04LogH2 := by
  have hBridge1 : q11EdgeS000G039082F04LogY = N3.frac (-4383344069) (29976394299) := rfl
  have hInt2 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4383344069 : Int) * (-4383344069 : Int) * (898584215169119701401 : Int) = (19213705227237476761 : Int) * 29976394299 * 29976394299 := rfl
  have hBridge6 : (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) = N3.frac (19213705227237476761) (898584215169119701401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F04LogY ^ 2) = (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) := pow_two q11EdgeS000G039082F04LogY
  have hBridge8 : (q11EdgeS000G039082F04LogY ^ 2) = N3.frac (19213705227237476761) (898584215169119701401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F04LogH2 = N3.frac (18912075818433413444869291580238172229243118131298885977422355744) (93114181677074443422122518098565656145778132120345701770586305795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F04LogH3 = N3.frac (3010762157509286016884457693168703867577197) (20724642188278305540789306391687060634978559) := rfl
  have hInt19 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20724642188278305540789306391687060634978559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18622836335414888684424503619713131229155626424069140354117261159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19213705227237476761 : Int) * (3010762157509286016884457693168703867577197 : Int) * (18622836335414888684424503619713131229155626424069140354117261159 : Int) = (57847896603704952088957592105008200017498341445949124661018917 : Int) * 898584215169119701401 * 20724642188278305540789306391687060634978559 := rfl
  have hBridge23 : ((q11EdgeS000G039082F04LogY ^ 2) * q11EdgeS000G039082F04LogH3) = N3.frac (57847896603704952088957592105008200017498341445949124661018917) (18622836335414888684424503619713131229155626424069140354117261159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18622836335414888684424503619713131229155626424069140354117261159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93114181677074443422122518098565656145778132120345701770586305795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18622836335414888684424503619713131229155626424069140354117261159 + (57847896603704952088957592105008200017498341445949124661018917 : Int) * 5) * (93114181677074443422122518098565656145778132120345701770586305795 : Int) = (18912075818433413444869291580238172229243118131298885977422355744 : Int) * 5 * 18622836335414888684424503619713131229155626424069140354117261159 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082F04LogY ^ 2) * q11EdgeS000G039082F04LogH3)) = N3.frac (18912075818433413444869291580238172229243118131298885977422355744) (93114181677074443422122518098565656145778132120345701770586305795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93114181677074443422122518098565656145778132120345701770586305795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93114181677074443422122518098565656145778132120345701770586305795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18912075818433413444869291580238172229243118131298885977422355744 : Int) * 93114181677074443422122518098565656145778132120345701770586305795 = (18912075818433413444869291580238172229243118131298885977422355744 : Int) * 93114181677074443422122518098565656145778132120345701770586305795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082F04LogY ^ 2) * q11EdgeS000G039082F04LogH3)) = q11EdgeS000G039082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F04LogY ^ 2) 2 3 q11EdgeS000G039082F04LogH3 q11EdgeS000G039082F04LogH2 q11EdgeS000G039082F04LogH3_exact hBridge32
theorem q11EdgeS000G039082F04LogH1_exact : hsum (q11EdgeS000G039082F04LogY ^ 2) 1 5 = q11EdgeS000G039082F04LogH1 := by
  have hBridge1 : q11EdgeS000G039082F04LogY = N3.frac (-4383344069) (29976394299) := rfl
  have hInt2 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4383344069 : Int) * (-4383344069 : Int) * (898584215169119701401 : Int) = (19213705227237476761 : Int) * 29976394299 * 29976394299 := rfl
  have hBridge6 : (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) = N3.frac (19213705227237476761) (898584215169119701401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F04LogY ^ 2) = (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) := pow_two q11EdgeS000G039082F04LogY
  have hBridge8 : (q11EdgeS000G039082F04LogY ^ 2) = N3.frac (19213705227237476761) (898584215169119701401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F04LogH1 = N3.frac (28253682337813467170851342454492917875159311096940932078023970740338432509309100171449) (83670933863408764840455171838220541612181610469294766185134797762885378965750075918795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F04LogH2 = N3.frac (18912075818433413444869291580238172229243118131298885977422355744) (93114181677074443422122518098565656145778132120345701770586305795) := rfl
  have hInt19 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93114181677074443422122518098565656145778132120345701770586305795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83670933863408764840455171838220541612181610469294766185134797762885378965750075918795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19213705227237476761 : Int) * (18912075818433413444869291580238172229243118131298885977422355744 : Int) * (83670933863408764840455171838220541612181610469294766185134797762885378965750075918795 : Int) = (363371050010545557366285175086070671098774273842676682979038152709972854059074865184 : Int) * 898584215169119701401 * 93114181677074443422122518098565656145778132120345701770586305795 := rfl
  have hBridge23 : ((q11EdgeS000G039082F04LogY ^ 2) * q11EdgeS000G039082F04LogH2) = N3.frac (363371050010545557366285175086070671098774273842676682979038152709972854059074865184) (83670933863408764840455171838220541612181610469294766185134797762885378965750075918795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83670933863408764840455171838220541612181610469294766185134797762885378965750075918795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83670933863408764840455171838220541612181610469294766185134797762885378965750075918795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83670933863408764840455171838220541612181610469294766185134797762885378965750075918795 + (363371050010545557366285175086070671098774273842676682979038152709972854059074865184 : Int) * 3) * (83670933863408764840455171838220541612181610469294766185134797762885378965750075918795 : Int) = (28253682337813467170851342454492917875159311096940932078023970740338432509309100171449 : Int) * 3 * 83670933863408764840455171838220541612181610469294766185134797762885378965750075918795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082F04LogY ^ 2) * q11EdgeS000G039082F04LogH2)) = N3.frac (28253682337813467170851342454492917875159311096940932078023970740338432509309100171449) (83670933863408764840455171838220541612181610469294766185134797762885378965750075918795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83670933863408764840455171838220541612181610469294766185134797762885378965750075918795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83670933863408764840455171838220541612181610469294766185134797762885378965750075918795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28253682337813467170851342454492917875159311096940932078023970740338432509309100171449 : Int) * 83670933863408764840455171838220541612181610469294766185134797762885378965750075918795 = (28253682337813467170851342454492917875159311096940932078023970740338432509309100171449 : Int) * 83670933863408764840455171838220541612181610469294766185134797762885378965750075918795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082F04LogY ^ 2) * q11EdgeS000G039082F04LogH2)) = q11EdgeS000G039082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F04LogY ^ 2) 1 4 q11EdgeS000G039082F04LogH2 q11EdgeS000G039082F04LogH1 q11EdgeS000G039082F04LogH2_exact hBridge32
theorem q11EdgeS000G039082F04LogH0_exact : hsum (q11EdgeS000G039082F04LogY ^ 2) 0 6 = q11EdgeS000G039082F04LogH0 := by
  have hBridge1 : q11EdgeS000G039082F04LogY = N3.frac (-4383344069) (29976394299) := rfl
  have hInt2 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4383344069 : Int) * (-4383344069 : Int) * (898584215169119701401 : Int) = (19213705227237476761 : Int) * 29976394299 * 29976394299 := rfl
  have hBridge6 : (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) = N3.frac (19213705227237476761) (898584215169119701401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F04LogY ^ 2) = (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) := pow_two q11EdgeS000G039082F04LogY
  have hBridge8 : (q11EdgeS000G039082F04LogY ^ 2) = N3.frac (19213705227237476761) (898584215169119701401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F04LogH0 = N3.frac (75728238362141239316102006649325289643894074114739113108764397281231369007814615273676151941225154376928484) (75185380438118485529202520458761518447663049157623668182828323253228223275509741946557187866304691123731795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F04LogH1 = N3.frac (28253682337813467170851342454492917875159311096940932078023970740338432509309100171449) (83670933863408764840455171838220541612181610469294766185134797762885378965750075918795) := rfl
  have hInt19 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83670933863408764840455171838220541612181610469294766185134797762885378965750075918795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75185380438118485529202520458761518447663049157623668182828323253228223275509741946557187866304691123731795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19213705227237476761 : Int) * (28253682337813467170851342454492917875159311096940932078023970740338432509309100171449 : Int) * (75185380438118485529202520458761518447663049157623668182828323253228223275509741946557187866304691123731795 : Int) = (542857924022753786899486190563771196231024957115444925936074028003145732304873327118964074920463253196689 : Int) * 898584215169119701401 * 83670933863408764840455171838220541612181610469294766185134797762885378965750075918795 := rfl
  have hBridge23 : ((q11EdgeS000G039082F04LogY ^ 2) * q11EdgeS000G039082F04LogH1) = N3.frac (542857924022753786899486190563771196231024957115444925936074028003145732304873327118964074920463253196689) (75185380438118485529202520458761518447663049157623668182828323253228223275509741946557187866304691123731795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75185380438118485529202520458761518447663049157623668182828323253228223275509741946557187866304691123731795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75185380438118485529202520458761518447663049157623668182828323253228223275509741946557187866304691123731795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75185380438118485529202520458761518447663049157623668182828323253228223275509741946557187866304691123731795 + (542857924022753786899486190563771196231024957115444925936074028003145732304873327118964074920463253196689 : Int) * 1) * (75185380438118485529202520458761518447663049157623668182828323253228223275509741946557187866304691123731795 : Int) = (75728238362141239316102006649325289643894074114739113108764397281231369007814615273676151941225154376928484 : Int) * 1 * 75185380438118485529202520458761518447663049157623668182828323253228223275509741946557187866304691123731795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082F04LogY ^ 2) * q11EdgeS000G039082F04LogH1)) = N3.frac (75728238362141239316102006649325289643894074114739113108764397281231369007814615273676151941225154376928484) (75185380438118485529202520458761518447663049157623668182828323253228223275509741946557187866304691123731795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75185380438118485529202520458761518447663049157623668182828323253228223275509741946557187866304691123731795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75185380438118485529202520458761518447663049157623668182828323253228223275509741946557187866304691123731795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75728238362141239316102006649325289643894074114739113108764397281231369007814615273676151941225154376928484 : Int) * 75185380438118485529202520458761518447663049157623668182828323253228223275509741946557187866304691123731795 = (75728238362141239316102006649325289643894074114739113108764397281231369007814615273676151941225154376928484 : Int) * 75185380438118485529202520458761518447663049157623668182828323253228223275509741946557187866304691123731795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082F04LogY ^ 2) * q11EdgeS000G039082F04LogH1)) = q11EdgeS000G039082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F04LogY ^ 2) 0 5 q11EdgeS000G039082F04LogH1 q11EdgeS000G039082F04LogH0 q11EdgeS000G039082F04LogH1_exact hBridge32
theorem q11EdgeS000G039082F04LogP0_exact : (q11EdgeS000G039082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G039082F04LogP0 := by
  have hBridge1 : q11EdgeS000G039082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G039082F04LogP1_exact : (q11EdgeS000G039082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G039082F04LogP1 := by
  have hBridge1 : q11EdgeS000G039082F04LogP1 = N3.frac (19213705227237476761) (898584215169119701401) := rfl
  have hBridge2 : q11EdgeS000G039082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082F04LogY = N3.frac (-4383344069) (29976394299) := rfl
  have hInt4 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4383344069 : Int) * (-4383344069 : Int) * (898584215169119701401 : Int) = (19213705227237476761 : Int) * 29976394299 * 29976394299 := rfl
  have hBridge8 : (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) = N3.frac (19213705227237476761) (898584215169119701401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F04LogY ^ 2) = (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) := pow_two q11EdgeS000G039082F04LogY
  have hBridge10 : (q11EdgeS000G039082F04LogY ^ 2) = N3.frac (19213705227237476761) (898584215169119701401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19213705227237476761 : Int) * (898584215169119701401 : Int) = (19213705227237476761 : Int) * 1 * 898584215169119701401 := rfl
  have hBridge15 : (q11EdgeS000G039082F04LogP0 * (q11EdgeS000G039082F04LogY ^ 2)) = N3.frac (19213705227237476761) (898584215169119701401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19213705227237476761 : Int) * 898584215169119701401 = (19213705227237476761 : Int) * 898584215169119701401 := rfl
  have hBridge19 : (q11EdgeS000G039082F04LogP0 * (q11EdgeS000G039082F04LogY ^ 2)) = q11EdgeS000G039082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F04LogY ^ 2) 0 q11EdgeS000G039082F04LogP0 q11EdgeS000G039082F04LogP1 q11EdgeS000G039082F04LogP0_exact hBridge19
theorem q11EdgeS000G039082F04LogP2_exact : (q11EdgeS000G039082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G039082F04LogP2 := by
  have hBridge1 : q11EdgeS000G039082F04LogP2 = N3.frac (369166468559172738497289854706015051121) (807453591751102813277505443831963401362801) := rfl
  have hBridge2 : q11EdgeS000G039082F04LogP1 = N3.frac (19213705227237476761) (898584215169119701401) := rfl
  have hBridge3 : q11EdgeS000G039082F04LogY = N3.frac (-4383344069) (29976394299) := rfl
  have hInt4 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4383344069 : Int) * (-4383344069 : Int) * (898584215169119701401 : Int) = (19213705227237476761 : Int) * 29976394299 * 29976394299 := rfl
  have hBridge8 : (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) = N3.frac (19213705227237476761) (898584215169119701401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F04LogY ^ 2) = (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) := pow_two q11EdgeS000G039082F04LogY
  have hBridge10 : (q11EdgeS000G039082F04LogY ^ 2) = N3.frac (19213705227237476761) (898584215169119701401) := hBridge9.trans hBridge8
  have hInt11 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (807453591751102813277505443831963401362801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19213705227237476761 : Int) * (19213705227237476761 : Int) * (807453591751102813277505443831963401362801 : Int) = (369166468559172738497289854706015051121 : Int) * 898584215169119701401 * 898584215169119701401 := rfl
  have hBridge15 : (q11EdgeS000G039082F04LogP1 * (q11EdgeS000G039082F04LogY ^ 2)) = N3.frac (369166468559172738497289854706015051121) (807453591751102813277505443831963401362801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (807453591751102813277505443831963401362801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (807453591751102813277505443831963401362801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (369166468559172738497289854706015051121 : Int) * 807453591751102813277505443831963401362801 = (369166468559172738497289854706015051121 : Int) * 807453591751102813277505443831963401362801 := rfl
  have hBridge19 : (q11EdgeS000G039082F04LogP1 * (q11EdgeS000G039082F04LogY ^ 2)) = q11EdgeS000G039082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F04LogY ^ 2) 1 q11EdgeS000G039082F04LogP1 q11EdgeS000G039082F04LogP2 q11EdgeS000G039082F04LogP1_exact hBridge19
theorem q11EdgeS000G039082F04LogP3_exact : (q11EdgeS000G039082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G039082F04LogP3 := by
  have hBridge1 : q11EdgeS000G039082F04LogP3 = N3.frac (7093055706676176861684522885476868338037974971024464499081) (725565052029151507185370270897914203733336094444252221588984201) := rfl
  have hBridge2 : q11EdgeS000G039082F04LogP2 = N3.frac (369166468559172738497289854706015051121) (807453591751102813277505443831963401362801) := rfl
  have hBridge3 : q11EdgeS000G039082F04LogY = N3.frac (-4383344069) (29976394299) := rfl
  have hInt4 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4383344069 : Int) * (-4383344069 : Int) * (898584215169119701401 : Int) = (19213705227237476761 : Int) * 29976394299 * 29976394299 := rfl
  have hBridge8 : (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) = N3.frac (19213705227237476761) (898584215169119701401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F04LogY ^ 2) = (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) := pow_two q11EdgeS000G039082F04LogY
  have hBridge10 : (q11EdgeS000G039082F04LogY ^ 2) = N3.frac (19213705227237476761) (898584215169119701401) := hBridge9.trans hBridge8
  have hInt11 : (807453591751102813277505443831963401362801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (725565052029151507185370270897914203733336094444252221588984201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (369166468559172738497289854706015051121 : Int) * (19213705227237476761 : Int) * (725565052029151507185370270897914203733336094444252221588984201 : Int) = (7093055706676176861684522885476868338037974971024464499081 : Int) * 807453591751102813277505443831963401362801 * 898584215169119701401 := rfl
  have hBridge15 : (q11EdgeS000G039082F04LogP2 * (q11EdgeS000G039082F04LogY ^ 2)) = N3.frac (7093055706676176861684522885476868338037974971024464499081) (725565052029151507185370270897914203733336094444252221588984201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (725565052029151507185370270897914203733336094444252221588984201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (725565052029151507185370270897914203733336094444252221588984201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7093055706676176861684522885476868338037974971024464499081 : Int) * 725565052029151507185370270897914203733336094444252221588984201 = (7093055706676176861684522885476868338037974971024464499081 : Int) * 725565052029151507185370270897914203733336094444252221588984201 := rfl
  have hBridge19 : (q11EdgeS000G039082F04LogP2 * (q11EdgeS000G039082F04LogY ^ 2)) = q11EdgeS000G039082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F04LogY ^ 2) 2 q11EdgeS000G039082F04LogP2 q11EdgeS000G039082F04LogP3 q11EdgeS000G039082F04LogP2_exact hBridge19
theorem q11EdgeS000G039082F04LogP4_exact : (q11EdgeS000G039082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G039082F04LogP4 := by
  have hBridge1 : q11EdgeS000G039082F04LogP4 = N3.frac (136283881508450674058538397946664013072824463258608638481986505077388243356641) (651981302831756609146403936401718506068947614046452723520530891658847108824026565601) := rfl
  have hBridge2 : q11EdgeS000G039082F04LogP3 = N3.frac (7093055706676176861684522885476868338037974971024464499081) (725565052029151507185370270897914203733336094444252221588984201) := rfl
  have hBridge3 : q11EdgeS000G039082F04LogY = N3.frac (-4383344069) (29976394299) := rfl
  have hInt4 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4383344069 : Int) * (-4383344069 : Int) * (898584215169119701401 : Int) = (19213705227237476761 : Int) * 29976394299 * 29976394299 := rfl
  have hBridge8 : (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) = N3.frac (19213705227237476761) (898584215169119701401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F04LogY ^ 2) = (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) := pow_two q11EdgeS000G039082F04LogY
  have hBridge10 : (q11EdgeS000G039082F04LogY ^ 2) = N3.frac (19213705227237476761) (898584215169119701401) := hBridge9.trans hBridge8
  have hInt11 : (725565052029151507185370270897914203733336094444252221588984201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (651981302831756609146403936401718506068947614046452723520530891658847108824026565601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7093055706676176861684522885476868338037974971024464499081 : Int) * (19213705227237476761 : Int) * (651981302831756609146403936401718506068947614046452723520530891658847108824026565601 : Int) = (136283881508450674058538397946664013072824463258608638481986505077388243356641 : Int) * 725565052029151507185370270897914203733336094444252221588984201 * 898584215169119701401 := rfl
  have hBridge15 : (q11EdgeS000G039082F04LogP3 * (q11EdgeS000G039082F04LogY ^ 2)) = N3.frac (136283881508450674058538397946664013072824463258608638481986505077388243356641) (651981302831756609146403936401718506068947614046452723520530891658847108824026565601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (651981302831756609146403936401718506068947614046452723520530891658847108824026565601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (651981302831756609146403936401718506068947614046452723520530891658847108824026565601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (136283881508450674058538397946664013072824463258608638481986505077388243356641 : Int) * 651981302831756609146403936401718506068947614046452723520530891658847108824026565601 = (136283881508450674058538397946664013072824463258608638481986505077388243356641 : Int) * 651981302831756609146403936401718506068947614046452723520530891658847108824026565601 := rfl
  have hBridge19 : (q11EdgeS000G039082F04LogP3 * (q11EdgeS000G039082F04LogY ^ 2)) = q11EdgeS000G039082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F04LogY ^ 2) 3 q11EdgeS000G039082F04LogP3 q11EdgeS000G039082F04LogP4 q11EdgeS000G039082F04LogP3_exact hBridge19
theorem q11EdgeS000G039082F04LogP5_exact : (q11EdgeS000G039082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G039082F04LogP5 := by
  have hBridge1 : q11EdgeS000G039082F04LogP5 = N3.frac (2618518326527131615587347180811712838328626541945194260604915342782198642961329421234321872519801) (585860107310014172954824834743596247644127655773690920905155765609570570977997989193952113243932658107001) := rfl
  have hBridge2 : q11EdgeS000G039082F04LogP4 = N3.frac (136283881508450674058538397946664013072824463258608638481986505077388243356641) (651981302831756609146403936401718506068947614046452723520530891658847108824026565601) := rfl
  have hBridge3 : q11EdgeS000G039082F04LogY = N3.frac (-4383344069) (29976394299) := rfl
  have hInt4 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4383344069 : Int) * (-4383344069 : Int) * (898584215169119701401 : Int) = (19213705227237476761 : Int) * 29976394299 * 29976394299 := rfl
  have hBridge8 : (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) = N3.frac (19213705227237476761) (898584215169119701401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F04LogY ^ 2) = (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) := pow_two q11EdgeS000G039082F04LogY
  have hBridge10 : (q11EdgeS000G039082F04LogY ^ 2) = N3.frac (19213705227237476761) (898584215169119701401) := hBridge9.trans hBridge8
  have hInt11 : (651981302831756609146403936401718506068947614046452723520530891658847108824026565601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (585860107310014172954824834743596247644127655773690920905155765609570570977997989193952113243932658107001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (136283881508450674058538397946664013072824463258608638481986505077388243356641 : Int) * (19213705227237476761 : Int) * (585860107310014172954824834743596247644127655773690920905155765609570570977997989193952113243932658107001 : Int) = (2618518326527131615587347180811712838328626541945194260604915342782198642961329421234321872519801 : Int) * 651981302831756609146403936401718506068947614046452723520530891658847108824026565601 * 898584215169119701401 := rfl
  have hBridge15 : (q11EdgeS000G039082F04LogP4 * (q11EdgeS000G039082F04LogY ^ 2)) = N3.frac (2618518326527131615587347180811712838328626541945194260604915342782198642961329421234321872519801) (585860107310014172954824834743596247644127655773690920905155765609570570977997989193952113243932658107001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (585860107310014172954824834743596247644127655773690920905155765609570570977997989193952113243932658107001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (585860107310014172954824834743596247644127655773690920905155765609570570977997989193952113243932658107001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2618518326527131615587347180811712838328626541945194260604915342782198642961329421234321872519801 : Int) * 585860107310014172954824834743596247644127655773690920905155765609570570977997989193952113243932658107001 = (2618518326527131615587347180811712838328626541945194260604915342782198642961329421234321872519801 : Int) * 585860107310014172954824834743596247644127655773690920905155765609570570977997989193952113243932658107001 := rfl
  have hBridge19 : (q11EdgeS000G039082F04LogP4 * (q11EdgeS000G039082F04LogY ^ 2)) = q11EdgeS000G039082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F04LogY ^ 2) 4 q11EdgeS000G039082F04LogP4 q11EdgeS000G039082F04LogP5 q11EdgeS000G039082F04LogP4_exact hBridge19
theorem q11EdgeS000G039082F04LogP6_exact : (q11EdgeS000G039082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G039082F04LogP6 := by
  have hBridge1 : q11EdgeS000G039082F04LogP6 = N3.frac (50311439258011478730530370797716101385699384648411712597274837476031071985101523121827826913042859515017284249844561) (526444644726065333654512918857777106380340216721671192669759205268144619730650225103062038900149937164849708203223231027608401) := rfl
  have hBridge2 : q11EdgeS000G039082F04LogP5 = N3.frac (2618518326527131615587347180811712838328626541945194260604915342782198642961329421234321872519801) (585860107310014172954824834743596247644127655773690920905155765609570570977997989193952113243932658107001) := rfl
  have hBridge3 : q11EdgeS000G039082F04LogY = N3.frac (-4383344069) (29976394299) := rfl
  have hInt4 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4383344069 : Int) * (-4383344069 : Int) * (898584215169119701401 : Int) = (19213705227237476761 : Int) * 29976394299 * 29976394299 := rfl
  have hBridge8 : (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) = N3.frac (19213705227237476761) (898584215169119701401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F04LogY ^ 2) = (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) := pow_two q11EdgeS000G039082F04LogY
  have hBridge10 : (q11EdgeS000G039082F04LogY ^ 2) = N3.frac (19213705227237476761) (898584215169119701401) := hBridge9.trans hBridge8
  have hInt11 : (585860107310014172954824834743596247644127655773690920905155765609570570977997989193952113243932658107001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (526444644726065333654512918857777106380340216721671192669759205268144619730650225103062038900149937164849708203223231027608401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2618518326527131615587347180811712838328626541945194260604915342782198642961329421234321872519801 : Int) * (19213705227237476761 : Int) * (526444644726065333654512918857777106380340216721671192669759205268144619730650225103062038900149937164849708203223231027608401 : Int) = (50311439258011478730530370797716101385699384648411712597274837476031071985101523121827826913042859515017284249844561 : Int) * 585860107310014172954824834743596247644127655773690920905155765609570570977997989193952113243932658107001 * 898584215169119701401 := rfl
  have hBridge15 : (q11EdgeS000G039082F04LogP5 * (q11EdgeS000G039082F04LogY ^ 2)) = N3.frac (50311439258011478730530370797716101385699384648411712597274837476031071985101523121827826913042859515017284249844561) (526444644726065333654512918857777106380340216721671192669759205268144619730650225103062038900149937164849708203223231027608401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (526444644726065333654512918857777106380340216721671192669759205268144619730650225103062038900149937164849708203223231027608401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (526444644726065333654512918857777106380340216721671192669759205268144619730650225103062038900149937164849708203223231027608401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50311439258011478730530370797716101385699384648411712597274837476031071985101523121827826913042859515017284249844561 : Int) * 526444644726065333654512918857777106380340216721671192669759205268144619730650225103062038900149937164849708203223231027608401 = (50311439258011478730530370797716101385699384648411712597274837476031071985101523121827826913042859515017284249844561 : Int) * 526444644726065333654512918857777106380340216721671192669759205268144619730650225103062038900149937164849708203223231027608401 := rfl
  have hBridge19 : (q11EdgeS000G039082F04LogP5 * (q11EdgeS000G039082F04LogY ^ 2)) = q11EdgeS000G039082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F04LogY ^ 2) 5 q11EdgeS000G039082F04LogP5 q11EdgeS000G039082F04LogP6 q11EdgeS000G039082F04LogP5_exact hBridge19
def q11EdgeS000G039082F04LogPositive : QI := ⟨((4248863058121 : Rat) / 1099511627776), ((2124431529093 : Rat) / 549755813888)⟩
theorem q11EdgeS000G039082F04LogPositive_exact : logPos q11EdgeS000G039082F04LogArgument q11EdgeS000G039082F04LogK = q11EdgeS000G039082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G039082F04LogArgument q11EdgeS000G039082F04LogK q11EdgeS000G039082F04LogDown q11EdgeS000G039082F04LogUp q11EdgeS000G039082F04LogY q11EdgeS000G039082F04LogH0 q11EdgeS000G039082F04LogP6 q11EdgeS000G039082F04LogPositive
    q11EdgeS000G039082F04LogDown_exact q11EdgeS000G039082F04LogUp_exact q11EdgeS000G039082F04LogY_exact q11EdgeS000G039082F04LogH0_exact q11EdgeS000G039082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F04LogDown = N3.frac (12796525115) (17179869184) := rfl
  have hBridge5 : q11EdgeS000G039082F04LogUp = N3.frac (818977607361) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G039082F04LogY = N3.frac (-4383344069) (29976394299) := rfl
  have hBridge7 : q11EdgeS000G039082F04LogH0 = N3.frac (75728238362141239316102006649325289643894074114739113108764397281231369007814615273676151941225154376928484) (75185380438118485529202520458761518447663049157623668182828323253228223275509741946557187866304691123731795) := rfl
  have hBridge8 : q11EdgeS000G039082F04LogP6 = N3.frac (50311439258011478730530370797716101385699384648411712597274837476031071985101523121827826913042859515017284249844561) (526444644726065333654512918857777106380340216721671192669759205268144619730650225103062038900149937164849708203223231027608401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (12796525115 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12796525114 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G039082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (29976394299 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29976394298 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4383344069 : Int) * 1 < (0 : Int) * 29976394299 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4383344068 rfl
  have hBridge16 : q11EdgeS000G039082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G039082F04LogY) = N3.frac (4383344069) (29976394299) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4383344069) (29976394299))
  have hInt18 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (75185380438118485529202520458761518447663049157623668182828323253228223275509741946557187866304691123731795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2253786609533361091904100432296449646195109956641546879303202638863799645541889334805738049032967917198389683243036705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4383344069 : Int) * (75728238362141239316102006649325289643894074114739113108764397281231369007814615273676151941225154376928484 : Int) * (2253786609533361091904100432296449646195109956641546879303202638863799645541889334805738049032967917198389683243036705 : Int) = (-331942924480510075496545347045318571212270211835088116927622572741045246357154608511385172438312117031718860778561396 : Int) * 29976394299 * 75185380438118485529202520458761518447663049157623668182828323253228223275509741946557187866304691123731795 := rfl
  have hBridge22 : (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogH0) = N3.frac (-331942924480510075496545347045318571212270211835088116927622572741045246357154608511385172438312117031718860778561396) (2253786609533361091904100432296449646195109956641546879303202638863799645541889334805738049032967917198389683243036705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2253786609533361091904100432296449646195109956641546879303202638863799645541889334805738049032967917198389683243036705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2253786609533361091904100432296449646195109956641546879303202638863799645541889334805738049032967917198389683243036705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-331942924480510075496545347045318571212270211835088116927622572741045246357154608511385172438312117031718860778561396 : Int) * (2253786609533361091904100432296449646195109956641546879303202638863799645541889334805738049032967917198389683243036705 : Int) = (-663885848961020150993090694090637142424540423670176233855245145482090492714309217022770344876624234063437721557122792 : Int) * 1 * 2253786609533361091904100432296449646195109956641546879303202638863799645541889334805738049032967917198389683243036705 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogH0)) = N3.frac (-663885848961020150993090694090637142424540423670176233855245145482090492714309217022770344876624234063437721557122792) (2253786609533361091904100432296449646195109956641546879303202638863799645541889334805738049032967917198389683243036705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (526444644726065333654512918857777106380340216721671192669759205268144619730650225103062038900149937164849708203223231027608401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15780912246905505284462673896470119243512346998215928809698300430502781145201386323342495590329770806673609016174914396000360383340905899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4383344069 : Int) * (50311439258011478730530370797716101385699384648411712597274837476031071985101523121827826913042859515017284249844561 : Int) * (15780912246905505284462673896470119243512346998215928809698300430502781145201386323342495590329770806673609016174914396000360383340905899 : Int) = (220532348874458376027389950060539671754808079115565130683397244413499729045606817738930369538444996997951229349043270631258709 : Int) * 29976394299 * 526444644726065333654512918857777106380340216721671192669759205268144619730650225103062038900149937164849708203223231027608401 := rfl
  have hBridge32 : ((-q11EdgeS000G039082F04LogY) * q11EdgeS000G039082F04LogP6) = N3.frac (220532348874458376027389950060539671754808079115565130683397244413499729045606817738930369538444996997951229349043270631258709) (15780912246905505284462673896470119243512346998215928809698300430502781145201386323342495590329770806673609016174914396000360383340905899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (29976394299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4383344069 : Int) * (-4383344069 : Int) * (898584215169119701401 : Int) = (19213705227237476761 : Int) * 29976394299 * 29976394299 := rfl
  have hBridge37 : (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) = N3.frac (19213705227237476761) (898584215169119701401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G039082F04LogY ^ 2) = (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogY) := pow_two q11EdgeS000G039082F04LogY
  have hBridge39 : (q11EdgeS000G039082F04LogY ^ 2) = N3.frac (19213705227237476761) (898584215169119701401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 898584215169119701401 - (19213705227237476761 : Int) * 1) * (898584215169119701401 : Int) = (879370509941882224640 : Int) * 1 * 898584215169119701401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G039082F04LogY ^ 2)) = N3.frac (879370509941882224640) (898584215169119701401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15780912246905505284462673896470119243512346998215928809698300430502781145201386323342495590329770806673609016174914396000360383340905899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (898584215169119701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15443481663315876946906205874348331737481787942453268212346802500753917536706064446306738721617971098605322173659827655013837816840847360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (879370509941882224640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (220532348874458376027389950060539671754808079115565130683397244413499729045606817738930369538444996997951229349043270631258709 : Int) * 898584215169119701401 * (15443481663315876946906205874348331737481787942453268212346802500753917536706064446306738721617971098605322173659827655013837816840847360 : Int) = (220532348874458376027389950060539671754808079115565130683397244413499729045606817738930369538444996997951229349043270631258709 : Int) * 15780912246905505284462673896470119243512346998215928809698300430502781145201386323342495590329770806673609016174914396000360383340905899 * (879370509941882224640 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G039082F04LogY) * q11EdgeS000G039082F04LogP6) / ((1 : Rat) - (q11EdgeS000G039082F04LogY ^ 2))) = N3.frac (220532348874458376027389950060539671754808079115565130683397244413499729045606817738930369538444996997951229349043270631258709) (15443481663315876946906205874348331737481787942453268212346802500753917536706064446306738721617971098605322173659827655013837816840847360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15443481663315876946906205874348331737481787942453268212346802500753917536706064446306738721617971098605322173659827655013837816840847360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7721740831657938473453102937174165868740893971226634106173401250376958768353032223153369360808985549302661086829913827506918908420423680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (220532348874458376027389950060539671754808079115565130683397244413499729045606817738930369538444996997951229349043270631258709 : Int) * (7721740831657938473453102937174165868740893971226634106173401250376958768353032223153369360808985549302661086829913827506918908420423680 : Int) = (220532348874458376027389950060539671754808079115565130683397244413499729045606817738930369538444996997951229349043270631258709 : Int) * 1 * 15443481663315876946906205874348331737481787942453268212346802500753917536706064446306738721617971098605322173659827655013837816840847360 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G039082F04LogY) * q11EdgeS000G039082F04LogP6) / ((1 : Rat) - (q11EdgeS000G039082F04LogY ^ 2)))) = N3.frac (220532348874458376027389950060539671754808079115565130683397244413499729045606817738930369538444996997951229349043270631258709) (7721740831657938473453102937174165868740893971226634106173401250376958768353032223153369360808985549302661086829913827506918908420423680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G039082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G039082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G039082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G039082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((818977607361 : Int) * 17179869184 - (12796525115 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS000G039082F04LogUp - q11EdgeS000G039082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818977607360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12796525115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (818977607360 : Int) = (1 : Int) * 1099511627776 * (12796525115 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G039082F04LogUp - q11EdgeS000G039082F04LogDown) / q11EdgeS000G039082F04LogDown) = N3.frac (1) (818977607360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2253786609533361091904100432296449646195109956641546879303202638863799645541889334805738049032967917198389683243036705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7721740831657938473453102937174165868740893971226634106173401250376958768353032223153369360808985549302661086829913827506918908420423680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (54052185821605569314171720560219161081186257798586438743213808752638711378471225562073585525662898845118627607809396792548432358942965760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-663885848961020150993090694090637142424540423670176233855245145482090492714309217022770344876624234063437721557122792 : Int) * 7721740831657938473453102937174165868740893971226634106173401250376958768353032223153369360808985549302661086829913827506918908420423680 - (220532348874458376027389950060539671754808079115565130683397244413499729045606817738930369538444996997951229349043270631258709 : Int) * 2253786609533361091904100432296449646195109956641546879303202638863799645541889334805738049032967917198389683243036705) * (54052185821605569314171720560219161081186257798586438743213808752638711378471225562073585525662898845118627607809396792548432358942965760 : Int) = (-15921862843654227123879528039652307221902267337440670566383419387514693846934717911835219543841405810723166635580953066612125480780847187 : Int) * 2253786609533361091904100432296449646195109956641546879303202638863799645541889334805738049032967917198389683243036705 * 7721740831657938473453102937174165868740893971226634106173401250376958768353032223153369360808985549302661086829913827506918908420423680 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082F04LogY) * q11EdgeS000G039082F04LogP6) / ((1 : Rat) - (q11EdgeS000G039082F04LogY ^ 2))))) = N3.frac (-15921862843654227123879528039652307221902267337440670566383419387514693846934717911835219543841405810723166635580953066612125480780847187) (54052185821605569314171720560219161081186257798586438743213808752638711378471225562073585525662898845118627607809396792548432358942965760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G039082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (54052185821605569314171720560219161081186257798586438743213808752638711378471225562073585525662898845118627607809396792548432358942965760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5154818136368328982751056724569240673178315906389850496598606944335814607474443966109617760244645962249624977856578521017878757376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-15921862843654227123879528039652307221902267337440670566383419387514693846934717911835219543841405810723166635580953066612125480780847187 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 54052185821605569314171720560219161081186257798586438743213808752638711378471225562073585525662898845118627607809396792548432358942965760) * (5154818136368328982751056724569240673178315906389850496598606944335814607474443966109617760244645962249624977856578521017878757376000000000000000000000 : Int) = (19919858778804271795068846707616541881887134451602987072262938585274141765965730161029575248002041960118463634735217523047943803094243593254377919886877 : Int) * 54052185821605569314171720560219161081186257798586438743213808752638711378471225562073585525662898845118627607809396792548432358942965760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082F04LogY) * q11EdgeS000G039082F04LogP6) / ((1 : Rat) - (q11EdgeS000G039082F04LogY ^ 2))))) + ((q11EdgeS000G039082F04LogK : Rat) * L2.lo)) = N3.frac (19919858778804271795068846707616541881887134451602987072262938585274141765965730161029575248002041960118463634735217523047943803094243593254377919886877) (5154818136368328982751056724569240673178315906389850496598606944335814607474443966109617760244645962249624977856578521017878757376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2253786609533361091904100432296449646195109956641546879303202638863799645541889334805738049032967917198389683243036705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7721740831657938473453102937174165868740893971226634106173401250376958768353032223153369360808985549302661086829913827506918908420423680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (54052185821605569314171720560219161081186257798586438743213808752638711378471225562073585525662898845118627607809396792548432358942965760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-663885848961020150993090694090637142424540423670176233855245145482090492714309217022770344876624234063437721557122792 : Int) * 7721740831657938473453102937174165868740893971226634106173401250376958768353032223153369360808985549302661086829913827506918908420423680 + (220532348874458376027389950060539671754808079115565130683397244413499729045606817738930369538444996997951229349043270631258709 : Int) * 2253786609533361091904100432296449646195109956641546879303202638863799645541889334805738049032967917198389683243036705) * (54052185821605569314171720560219161081186257798586438743213808752638711378471225562073585525662898845118627607809396792548432358942965760 : Int) = (-15921862840566774239637110775268847921054711932873357458765507557947132425145721705196724095496380637184936677609635855725519691943225261 : Int) * 2253786609533361091904100432296449646195109956641546879303202638863799645541889334805738049032967917198389683243036705 * 7721740831657938473453102937174165868740893971226634106173401250376958768353032223153369360808985549302661086829913827506918908420423680 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082F04LogY) * q11EdgeS000G039082F04LogP6) / ((1 : Rat) - (q11EdgeS000G039082F04LogY ^ 2))))) = N3.frac (-15921862840566774239637110775268847921054711932873357458765507557947132425145721705196724095496380637184936677609635855725519691943225261) (54052185821605569314171720560219161081186257798586438743213808752638711378471225562073585525662898845118627607809396792548432358942965760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (54052185821605569314171720560219161081186257798586438743213808752638711378471225562073585525662898845118627607809396792548432358942965760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818977607360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (10810437164321113862834344112043832216237251559717287748642761750527742275694245112414717105132579769023725521561879358509686471788593152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15921862840566774239637110775268847921054711932873357458765507557947132425145721705196724095496380637184936677609635855725519691943225261 : Int) * 818977607360 + (1 : Int) * 54052185821605569314171720560219161081186257798586438743213808752638711378471225562073585525662898845118627607809396792548432358942965760) * (10810437164321113862834344112043832216237251559717287748642761750527742275694245112414717105132579769023725521561879358509686471788593152 : Int) = (-3184372568100154930045456008175560090949561413746509535254602299987438146935533998208573718793309982754615369662584917099568517659959689 : Int) * 54052185821605569314171720560219161081186257798586438743213808752638711378471225562073585525662898845118627607809396792548432358942965760 * 818977607360 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082F04LogY) * q11EdgeS000G039082F04LogP6) / ((1 : Rat) - (q11EdgeS000G039082F04LogY ^ 2))))) + ((q11EdgeS000G039082F04LogUp - q11EdgeS000G039082F04LogDown) / q11EdgeS000G039082F04LogDown)) = N3.frac (-3184372568100154930045456008175560090949561413746509535254602299987438146935533998208573718793309982754615369662584917099568517659959689) (10810437164321113862834344112043832216237251559717287748642761750527742275694245112414717105132579769023725521561879358509686471788593152) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G039082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10810437164321113862834344112043832216237251559717287748642761750527742275694245112414717105132579769023725521561879358509686471788593152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5154818136368328982751056724569240673178315906389850496598606944335814607474443966109617760244645962249624977856578521017878757376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3184372568100154930045456008175560090949561413746509535254602299987438146935533998208573718793309982754615369662584917099568517659959689 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 10810437164321113862834344112043832216237251559717287748642761750527742275694245112414717105132579769023725521561879358509686471788593152) * (5154818136368328982751056724569240673178315906389850496598606944335814607474443966109617760244645962249624977856578521017878757376000000000000000000000 : Int) = (19919858779105008458312766186386239088674195245676991994805274613789864207135119005835119454444463229566031698511425053468723475538387377086478844774883 : Int) * 10810437164321113862834344112043832216237251559717287748642761750527742275694245112414717105132579769023725521561879358509686471788593152 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082F04LogY) * q11EdgeS000G039082F04LogP6) / ((1 : Rat) - (q11EdgeS000G039082F04LogY ^ 2))))) + ((q11EdgeS000G039082F04LogUp - q11EdgeS000G039082F04LogDown) / q11EdgeS000G039082F04LogDown)) + ((q11EdgeS000G039082F04LogK : Rat) * L2.hi)) = N3.frac (19919858779105008458312766186386239088674195245676991994805274613789864207135119005835119454444463229566031698511425053468723475538387377086478844774883) (5154818136368328982751056724569240673178315906389850496598606944335814607474443966109617760244645962249624977856578521017878757376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5154818136368328982751056724569240673178315906389850496598606944335814607474443966109617760244645962249624977856578521017878757376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248863058121 : Int) * 5154818136368328982751056724569240673178315906389850496598606944335814607474443966109617760244645962249624977856578521017878757376000000000000000000000 ≤ (19919858778804271795068846707616541881887134451602987072262938585274141765965730161029575248002041960118463634735217523047943803094243593254377919886877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3596117796221199080876778726525508825971262513760533632753723998797991787440281105163027060809320618891390970095877048929053304084319933093052051095552 rfl
  have hInt115 : (19919858778804271795068846707616541881887134451602987072262938585274141765965730161029575248002041960118463634735217523047943803094243593254377919886877 : Int) * 1099511627776 < ((4248863058121 : Int)+1) * 5154818136368328982751056724569240673178315906389850496598606944335814607474443966109617760244645962249624977856578521017878757376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1558700340147129901874277998043731847207053392629316863844882945537822820034162860946590699435325343358234007760701472088825453291680066906947948904447 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082F04LogY) * q11EdgeS000G039082F04LogP6) / ((1 : Rat) - (q11EdgeS000G039082F04LogY ^ 2))))) + ((q11EdgeS000G039082F04LogK : Rat) * L2.lo))) = N3.frac (4248863058121) 1099511627776 := root129_rdn_cert (4248863058121 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5154818136368328982751056724569240673178315906389850496598606944335814607474443966109617760244645962249624977856578521017878757376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248863058186 : Int)-1) * 5154818136368328982751056724569240673178315906389850496598606944335814607474443966109617760244645962249624977856578521017878757376000000000000000000000 < (19919858779105008458312766186386239088674195245676991994805274613789864207135119005835119454444463229566031698511425053468723475538387377086478844774883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4351215203892798821152398011175794449539331496770784837336014060072982604316019889180286394171837122045915540215347567897437031845478938619639609950207 rfl
  have hInt119 : (19919858779105008458312766186386239088674195245676991994805274613789864207135119005835119454444463229566031698511425053468723475538387377086478844774883 : Int) * 1099511627776 ≤ (4248863058186 : Int) * 5154818136368328982751056724569240673178315906389850496598606944335814607474443966109617760244645962249624977856578521017878757376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 803602932475530161598658713393446223638984409619065659262592884262832003158424076929331366072808840203709437641230953120441725530521061380360390049792 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082F04LogY) * q11EdgeS000G039082F04LogP6) / ((1 : Rat) - (q11EdgeS000G039082F04LogY ^ 2))))) + ((q11EdgeS000G039082F04LogUp - q11EdgeS000G039082F04LogDown) / q11EdgeS000G039082F04LogDown)) + ((q11EdgeS000G039082F04LogK : Rat) * L2.hi))) = N3.frac (4248863058186) 1099511627776 := root129_rup_cert (4248863058186 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G039082F04LogPositive.lo = N3.frac (4248863058121) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G039082F04LogPositive.hi = N3.frac (2124431529093) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248863058121 : Int) * 1099511627776 = (4248863058121 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082F04LogY) * q11EdgeS000G039082F04LogP6) / ((1 : Rat) - (q11EdgeS000G039082F04LogY ^ 2))))) + ((q11EdgeS000G039082F04LogK : Rat) * L2.lo))) = q11EdgeS000G039082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248863058186 : Int) * 549755813888 = (2124431529093 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G039082F04LogY * q11EdgeS000G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082F04LogY) * q11EdgeS000G039082F04LogP6) / ((1 : Rat) - (q11EdgeS000G039082F04LogY ^ 2))))) + ((q11EdgeS000G039082F04LogUp - q11EdgeS000G039082F04LogDown) / q11EdgeS000G039082F04LogDown)) + ((q11EdgeS000G039082F04LogK : Rat) * L2.hi))) = q11EdgeS000G039082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G039082F04LogValue : QI := ⟨((4248863058121 : Rat) / 1099511627776), ((2124431529093 : Rat) / 549755813888)⟩
theorem q11EdgeS000G039082F04LogValue_exact : logI q11EdgeS000G039082F04LogArgument = q11EdgeS000G039082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G039082F04LogArgument q11EdgeS000G039082F04LogK q11EdgeS000G039082F04LogPositive q11EdgeS000G039082F04LogValue q11EdgeS000G039082F04LogK_exact q11EdgeS000G039082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F04LogArgument = N3.frac (1193959358817635006003442503533400272073452601) (25045941929481746637651382504050840025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25045941929481746637651382504050840025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25045941929481746637651382504050840024999999 rfl
  have hInt7 : (0 : Int) * 25045941929481746637651382504050840025000000 < (1193959358817635006003442503533400272073452601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193959358817635006003442503533400272073452600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G039082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082F04LogPositive.lo = N3.frac (4248863058121) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G039082F04LogPositive.hi = N3.frac (2124431529093) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G039082F04LogValue.lo = N3.frac (4248863058121) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G039082F04LogValue.hi = N3.frac (2124431529093) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4248863058121 : Int) * 1099511627776 = (4248863058121 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G039082F04LogPositive.lo = q11EdgeS000G039082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2124431529093 : Int) * 549755813888 = (2124431529093 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G039082F04LogPositive.hi = q11EdgeS000G039082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G039082F04AtanMagnitude : Rat := ((34551974647959391881301 : Rat) / 346996749850000000000)
def q11EdgeS000G039082F04AtanReduced : Rat := ((346996749850000000000 : Rat) / 34551974647959391881301)
def q11EdgeS000G039082F04AtanRatio : Rat := ((346996749850000000000 : Rat) / 34551974647959391881301)
def q11EdgeS000G039082F04AtanDown : Rat := ((11042117423 : Rat) / 1099511627776)
def q11EdgeS000G039082F04AtanUp : Rat := ((690132339 : Rat) / 68719476736)
def q11EdgeS000G039082F04AtanIndex : Nat := 0
theorem q11EdgeS000G039082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G039082F04AtanArgument = q11EdgeS000G039082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G039082F04AtanArgument = N3.frac (34551974647959391881301) (346996749850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (0 : Int) * 346996749850000000000 ≤ (34551974647959391881301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34551974647959391881301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G039082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G039082F04AtanMagnitude = N3.frac (34551974647959391881301) (346996749850000000000) := rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34551974647959391881301 : Int) * 346996749850000000000 = (34551974647959391881301 : Int) * 346996749850000000000 := rfl
  have hBridge11 : q11EdgeS000G039082F04AtanArgument = q11EdgeS000G039082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G039082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G039082F04AtanMagnitude = q11EdgeS000G039082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G039082F04AtanMagnitude = N3.frac (34551974647959391881301) (346996749850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (1 : Int) * 346996749850000000000 < (34551974647959391881301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34204977898109391881300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G039082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34551974647959391881301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34551974647959391881301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 346996749850000000000 * (34551974647959391881301 : Int) = (346996749850000000000 : Int) * 1 * (34551974647959391881301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G039082F04AtanMagnitude) = N3.frac (346996749850000000000) (34551974647959391881301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G039082F04AtanReduced = N3.frac (346996749850000000000) (34551974647959391881301) := rfl
  have hInt14 : (34551974647959391881301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34551974647959391881301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (346996749850000000000 : Int) * 34551974647959391881301 = (346996749850000000000 : Int) * 34551974647959391881301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G039082F04AtanMagnitude) = q11EdgeS000G039082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G039082F04AtanIndex_exact : atIdx q11EdgeS000G039082F04AtanReduced = q11EdgeS000G039082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G039082F04AtanReduced = N3.frac (346996749850000000000) (34551974647959391881301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34551974647959391881301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34551974647959391881300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (346996749850000000000 : Int) * 8 < (1 : Int) * 34551974647959391881301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31776000649159391881300 rfl
  have hBridge13 : q11EdgeS000G039082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G039082F04AtanIndex]
theorem q11EdgeS000G039082F04AtanRatio_exact : (q11EdgeS000G039082F04AtanReduced - (q11EdgeS000G039082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G039082F04AtanReduced * ((q11EdgeS000G039082F04AtanIndex : Rat) / 4)) = q11EdgeS000G039082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G039082F04AtanReduced = N3.frac (346996749850000000000) (34551974647959391881301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G039082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G039082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G039082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G039082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34551974647959391881301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34551974647959391881301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((346996749850000000000 : Int) * 1 - (0 : Int) * 34551974647959391881301) * (34551974647959391881301 : Int) = (346996749850000000000 : Int) * 34551974647959391881301 * 1 := rfl
  have hBridge16 : (q11EdgeS000G039082F04AtanReduced - ((q11EdgeS000G039082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (346996749850000000000) (34551974647959391881301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34551974647959391881301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (346996749850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34551974647959391881301 * 1 := rfl
  have hBridge22 : (q11EdgeS000G039082F04AtanReduced * ((q11EdgeS000G039082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G039082F04AtanReduced * ((q11EdgeS000G039082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34551974647959391881301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34551974647959391881301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (346996749850000000000 : Int) * 1 * (34551974647959391881301 : Int) = (346996749850000000000 : Int) * 34551974647959391881301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082F04AtanReduced - ((q11EdgeS000G039082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082F04AtanReduced * ((q11EdgeS000G039082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (346996749850000000000) (34551974647959391881301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G039082F04AtanRatio = N3.frac (346996749850000000000) (34551974647959391881301) := rfl
  have hInt35 : (34551974647959391881301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34551974647959391881301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (346996749850000000000 : Int) * 34551974647959391881301 = (346996749850000000000 : Int) * 34551974647959391881301 := rfl
  have hBridge38 : ((q11EdgeS000G039082F04AtanReduced - ((q11EdgeS000G039082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082F04AtanReduced * ((q11EdgeS000G039082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G039082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G039082F04AtanDown_exact : rdn q11EdgeS000G039082F04AtanRatio = q11EdgeS000G039082F04AtanDown := by
  have hBridge1 : q11EdgeS000G039082F04AtanRatio = N3.frac (346996749850000000000) (34551974647959391881301) := rfl
  have hInt2 : 0 < (34551974647959391881301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11042117423 : Int) * 34551974647959391881301 ≤ (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268291344601479992677 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 < ((11042117423 : Int)+1) * 34551974647959391881301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33283683303357911888623 rfl
  have hBridge5 : (rdn q11EdgeS000G039082F04AtanRatio) = N3.frac (11042117423) 1099511627776 := root129_rdn_cert (11042117423 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082F04AtanDown = N3.frac (11042117423) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11042117423 : Int) * 1099511627776 = (11042117423 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G039082F04AtanRatio) = q11EdgeS000G039082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G039082F04AtanUp_exact : rup q11EdgeS000G039082F04AtanRatio = q11EdgeS000G039082F04AtanUp := by
  have hBridge1 : q11EdgeS000G039082F04AtanRatio = N3.frac (346996749850000000000) (34551974647959391881301) := rfl
  have hInt2 : 0 < (34551974647959391881301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11042117424 : Int)-1) * 34551974647959391881301 < (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1268291344601479992676 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 ≤ (11042117424 : Int) * 34551974647959391881301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33283683303357911888624 rfl
  have hBridge5 : (rup q11EdgeS000G039082F04AtanRatio) = N3.frac (11042117424) 1099511627776 := root129_rup_cert (11042117424 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082F04AtanUp = N3.frac (690132339) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11042117424 : Int) * 68719476736 = (690132339 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G039082F04AtanRatio) = q11EdgeS000G039082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G039082F04AtanH0 : Rat := ((8947195040587027064820039501036400537366262299129467796923161229005463084364245635602409814702172845330868524407908703639653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G039082F04AtanH1 : Rat := ((2466915745112213283807105427367622688703753398845120922861472803701404215268852853524216269029692603 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G039082F04AtanH2 : Rat := ((1224336814555909559815971997691809495381819535011211443628015930653717541413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G039082F04AtanH3 : Rat := ((144677313052236476368846351101954065363781199558399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G039082F04AtanH4 : Rat := ((13297086660546271040319575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G039082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082F04AtanP1 : Rat := ((121928357183320160929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G039082F04AtanP2 : Rat := ((14866524285423301087703408709034458143041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G039082F04AtanP3 : Rat := ((1812650883147595775598675811476272165328317116625590621445089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G039082F04AtanP4 : Rat := ((221013544329080793025598464711133430682443950018126036567957201651759834016727681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G039082F04AtanP5 : Rat := ((26947818375307726927764046056046630178264087580997719069998237934359615771837434048754963958888975649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G039082F04AtanP6 : Rat := ((3285703224175758914953803639580987214156993308662676800162305326525550992084662506512395606945732371326700649018642217921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G039082F04AtanH6_exact : hsum (-q11EdgeS000G039082F04AtanDown ^ 2) 6 0 = q11EdgeS000G039082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G039082F04AtanDown = N3.frac (11042117423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11042117423 : Int) * (11042117423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (121928357183320160929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F04AtanDown ^ 2) = (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) := pow_two q11EdgeS000G039082F04AtanDown
  have hBridge8 : (q11EdgeS000G039082F04AtanDown ^ 2) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F04AtanDown ^ 2)) = N3.frac (-121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G039082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G039082F04AtanH5_exact : hsum (-q11EdgeS000G039082F04AtanDown ^ 2) 5 1 = q11EdgeS000G039082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G039082F04AtanDown = N3.frac (11042117423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11042117423 : Int) * (11042117423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (121928357183320160929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F04AtanDown ^ 2) = (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) := pow_two q11EdgeS000G039082F04AtanDown
  have hBridge8 : (q11EdgeS000G039082F04AtanDown ^ 2) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F04AtanDown ^ 2)) = N3.frac (-121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-121928357183320160929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F04AtanDown ^ 2)) * q11EdgeS000G039082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082F04AtanDown ^ 2)) * q11EdgeS000G039082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082F04AtanDown ^ 2)) * q11EdgeS000G039082F04AtanH6)) = q11EdgeS000G039082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F04AtanDown ^ 2) 5 0 q11EdgeS000G039082F04AtanH6 q11EdgeS000G039082F04AtanH5 q11EdgeS000G039082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e8ce6b21d5844df3 : q11EdgeS000G039082F04AtanH4 = N3.frac (13297086660546271040319575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G039082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F04AtanH4_exact : hsum (-q11EdgeS000G039082F04AtanDown ^ 2) 4 2 = q11EdgeS000G039082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G039082F04AtanDown = N3.frac (11042117423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11042117423 : Int) * (11042117423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (121928357183320160929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F04AtanDown ^ 2) = (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) := pow_two q11EdgeS000G039082F04AtanDown
  have hBridge8 : (q11EdgeS000G039082F04AtanDown ^ 2) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F04AtanDown ^ 2)) = N3.frac (-121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F04AtanH4 = N3.frac (13297086660546271040319575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8ce6b21d5844df3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-121928357183320160929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-121928357183320160929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F04AtanDown ^ 2)) * q11EdgeS000G039082F04AtanH5) = N3.frac (-121928357183320160929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-121928357183320160929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297086660546271040319575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082F04AtanDown ^ 2)) * q11EdgeS000G039082F04AtanH5)) = N3.frac (13297086660546271040319575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297086660546271040319575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297086660546271040319575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082F04AtanDown ^ 2)) * q11EdgeS000G039082F04AtanH5)) = q11EdgeS000G039082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F04AtanDown ^ 2) 4 1 q11EdgeS000G039082F04AtanH5 q11EdgeS000G039082F04AtanH4 q11EdgeS000G039082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b3f76e571573f4b6 : q11EdgeS000G039082F04AtanH3 = N3.frac (144677313052236476368846351101954065363781199558399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G039082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F04AtanH3_exact : hsum (-q11EdgeS000G039082F04AtanDown ^ 2) 3 3 = q11EdgeS000G039082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G039082F04AtanDown = N3.frac (11042117423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11042117423 : Int) * (11042117423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (121928357183320160929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F04AtanDown ^ 2) = (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) := pow_two q11EdgeS000G039082F04AtanDown
  have hBridge8 : (q11EdgeS000G039082F04AtanDown ^ 2) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F04AtanDown ^ 2)) = N3.frac (-121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F04AtanH3 = N3.frac (144677313052236476368846351101954065363781199558399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b3f76e571573f4b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F04AtanH4 = N3.frac (13297086660546271040319575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8ce6b21d5844df3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-121928357183320160929 : Int) * (13297086660546271040319575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1621291931844647616921048136850511736588885175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F04AtanDown ^ 2)) * q11EdgeS000G039082F04AtanH4) = N3.frac (-1621291931844647616921048136850511736588885175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1621291931844647616921048136850511736588885175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144677313052236476368846351101954065363781199558399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082F04AtanDown ^ 2)) * q11EdgeS000G039082F04AtanH4)) = N3.frac (144677313052236476368846351101954065363781199558399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144677313052236476368846351101954065363781199558399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144677313052236476368846351101954065363781199558399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082F04AtanDown ^ 2)) * q11EdgeS000G039082F04AtanH4)) = q11EdgeS000G039082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F04AtanDown ^ 2) 3 2 q11EdgeS000G039082F04AtanH4 q11EdgeS000G039082F04AtanH3 q11EdgeS000G039082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_91df918c46fa4a90 : q11EdgeS000G039082F04AtanH2 = N3.frac (1224336814555909559815971997691809495381819535011211443628015930653717541413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G039082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F04AtanH2_exact : hsum (-q11EdgeS000G039082F04AtanDown ^ 2) 2 4 = q11EdgeS000G039082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G039082F04AtanDown = N3.frac (11042117423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11042117423 : Int) * (11042117423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (121928357183320160929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F04AtanDown ^ 2) = (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) := pow_two q11EdgeS000G039082F04AtanDown
  have hBridge8 : (q11EdgeS000G039082F04AtanDown ^ 2) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F04AtanDown ^ 2)) = N3.frac (-121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F04AtanH2 = N3.frac (1224336814555909559815971997691809495381819535011211443628015930653717541413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_91df918c46fa4a90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F04AtanH3 = N3.frac (144677313052236476368846351101954065363781199558399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b3f76e571573f4b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-121928357183320160929 : Int) * (144677313052236476368846351101954065363781199558399 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-17640267102156117050634064606607217325361104718498870051433368413592671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F04AtanDown ^ 2)) * q11EdgeS000G039082F04AtanH3) = N3.frac (-17640267102156117050634064606607217325361104718498870051433368413592671) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-17640267102156117050634064606607217325361104718498870051433368413592671 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224336814555909559815971997691809495381819535011211443628015930653717541413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082F04AtanDown ^ 2)) * q11EdgeS000G039082F04AtanH3)) = N3.frac (1224336814555909559815971997691809495381819535011211443628015930653717541413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224336814555909559815971997691809495381819535011211443628015930653717541413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224336814555909559815971997691809495381819535011211443628015930653717541413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082F04AtanDown ^ 2)) * q11EdgeS000G039082F04AtanH3)) = q11EdgeS000G039082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F04AtanDown ^ 2) 2 3 q11EdgeS000G039082F04AtanH3 q11EdgeS000G039082F04AtanH2 q11EdgeS000G039082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3b21069488e6261c : q11EdgeS000G039082F04AtanH1 = N3.frac (2466915745112213283807105427367622688703753398845120922861472803701404215268852853524216269029692603) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G039082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F04AtanH1_exact : hsum (-q11EdgeS000G039082F04AtanDown ^ 2) 1 5 = q11EdgeS000G039082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G039082F04AtanDown = N3.frac (11042117423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11042117423 : Int) * (11042117423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (121928357183320160929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F04AtanDown ^ 2) = (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) := pow_two q11EdgeS000G039082F04AtanDown
  have hBridge8 : (q11EdgeS000G039082F04AtanDown ^ 2) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F04AtanDown ^ 2)) = N3.frac (-121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F04AtanH1 = N3.frac (2466915745112213283807105427367622688703753398845120922861472803701404215268852853524216269029692603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3b21069488e6261c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F04AtanH2 = N3.frac (1224336814555909559815971997691809495381819535011211443628015930653717541413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_91df918c46fa4a90
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-121928357183320160929 : Int) * (1224336814555909559815971997691809495381819535011211443628015930653717541413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-149281376437861359144643258210003662370324476813026427360253333259568007786981752304941382052677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F04AtanDown ^ 2)) * q11EdgeS000G039082F04AtanH2) = N3.frac (-149281376437861359144643258210003662370324476813026427360253333259568007786981752304941382052677) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-149281376437861359144643258210003662370324476813026427360253333259568007786981752304941382052677 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466915745112213283807105427367622688703753398845120922861472803701404215268852853524216269029692603 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082F04AtanDown ^ 2)) * q11EdgeS000G039082F04AtanH2)) = N3.frac (2466915745112213283807105427367622688703753398845120922861472803701404215268852853524216269029692603) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466915745112213283807105427367622688703753398845120922861472803701404215268852853524216269029692603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466915745112213283807105427367622688703753398845120922861472803701404215268852853524216269029692603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082F04AtanDown ^ 2)) * q11EdgeS000G039082F04AtanH2)) = q11EdgeS000G039082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F04AtanDown ^ 2) 1 4 q11EdgeS000G039082F04AtanH2 q11EdgeS000G039082F04AtanH1 q11EdgeS000G039082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_681f7113973c3d67 : q11EdgeS000G039082F04AtanH0 = N3.frac (8947195040587027064820039501036400537366262299129467796923161229005463084364245635602409814702172845330868524407908703639653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G039082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F04AtanH0_exact : hsum (-q11EdgeS000G039082F04AtanDown ^ 2) 0 6 = q11EdgeS000G039082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G039082F04AtanDown = N3.frac (11042117423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11042117423 : Int) * (11042117423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (121928357183320160929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F04AtanDown ^ 2) = (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) := pow_two q11EdgeS000G039082F04AtanDown
  have hBridge8 : (q11EdgeS000G039082F04AtanDown ^ 2) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F04AtanDown ^ 2)) = N3.frac (-121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F04AtanH0 = N3.frac (8947195040587027064820039501036400537366262299129467796923161229005463084364245635602409814702172845330868524407908703639653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_681f7113973c3d67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F04AtanH1 = N3.frac (2466915745112213283807105427367622688703753398845120922861472803701404215268852853524216269029692603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3b21069488e6261c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-121928357183320160929 : Int) * (2466915745112213283807105427367622688703753398845120922861472803701404215268852853524216269029692603 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-300786984111198337720429954035607186168273023791675035073441407880925924109103789311334413504740594535966477661360908187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F04AtanDown ^ 2)) * q11EdgeS000G039082F04AtanH1) = N3.frac (-300786984111198337720429954035607186168273023791675035073441407880925924109103789311334413504740594535966477661360908187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-300786984111198337720429954035607186168273023791675035073441407880925924109103789311334413504740594535966477661360908187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947195040587027064820039501036400537366262299129467796923161229005463084364245635602409814702172845330868524407908703639653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082F04AtanDown ^ 2)) * q11EdgeS000G039082F04AtanH1)) = N3.frac (8947195040587027064820039501036400537366262299129467796923161229005463084364245635602409814702172845330868524407908703639653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947195040587027064820039501036400537366262299129467796923161229005463084364245635602409814702172845330868524407908703639653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947195040587027064820039501036400537366262299129467796923161229005463084364245635602409814702172845330868524407908703639653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082F04AtanDown ^ 2)) * q11EdgeS000G039082F04AtanH1)) = q11EdgeS000G039082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F04AtanDown ^ 2) 0 5 q11EdgeS000G039082F04AtanH1 q11EdgeS000G039082F04AtanH0 q11EdgeS000G039082F04AtanH1_exact hBridge33
theorem q11EdgeS000G039082F04AtanP0_exact : (q11EdgeS000G039082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G039082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G039082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9f719b1cfe692411 : q11EdgeS000G039082F04AtanP1 = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G039082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F04AtanP1_exact : (q11EdgeS000G039082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G039082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G039082F04AtanP1 = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9f719b1cfe692411
  have hBridge2 : q11EdgeS000G039082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082F04AtanDown = N3.frac (11042117423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11042117423 : Int) * (11042117423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (121928357183320160929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F04AtanDown ^ 2) = (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) := pow_two q11EdgeS000G039082F04AtanDown
  have hBridge10 : (q11EdgeS000G039082F04AtanDown ^ 2) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (121928357183320160929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (121928357183320160929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F04AtanP0 * (q11EdgeS000G039082F04AtanDown ^ 2)) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121928357183320160929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (121928357183320160929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F04AtanP0 * (q11EdgeS000G039082F04AtanDown ^ 2)) = q11EdgeS000G039082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F04AtanDown ^ 2) 0 q11EdgeS000G039082F04AtanP0 q11EdgeS000G039082F04AtanP1 q11EdgeS000G039082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_af12898993c5ecb1 : q11EdgeS000G039082F04AtanP2 = N3.frac (14866524285423301087703408709034458143041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G039082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F04AtanP2_exact : (q11EdgeS000G039082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G039082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G039082F04AtanP2 = N3.frac (14866524285423301087703408709034458143041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af12898993c5ecb1
  have hBridge2 : q11EdgeS000G039082F04AtanP1 = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9f719b1cfe692411
  have hBridge3 : q11EdgeS000G039082F04AtanDown = N3.frac (11042117423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11042117423 : Int) * (11042117423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (121928357183320160929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F04AtanDown ^ 2) = (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) := pow_two q11EdgeS000G039082F04AtanDown
  have hBridge10 : (q11EdgeS000G039082F04AtanDown ^ 2) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121928357183320160929 : Int) * (121928357183320160929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (14866524285423301087703408709034458143041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F04AtanP1 * (q11EdgeS000G039082F04AtanDown ^ 2)) = N3.frac (14866524285423301087703408709034458143041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14866524285423301087703408709034458143041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (14866524285423301087703408709034458143041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F04AtanP1 * (q11EdgeS000G039082F04AtanDown ^ 2)) = q11EdgeS000G039082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F04AtanDown ^ 2) 1 q11EdgeS000G039082F04AtanP1 q11EdgeS000G039082F04AtanP2 q11EdgeS000G039082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2b15c0882b3d68bd : q11EdgeS000G039082F04AtanP3 = N3.frac (1812650883147595775598675811476272165328317116625590621445089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G039082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F04AtanP3_exact : (q11EdgeS000G039082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G039082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G039082F04AtanP3 = N3.frac (1812650883147595775598675811476272165328317116625590621445089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2b15c0882b3d68bd
  have hBridge2 : q11EdgeS000G039082F04AtanP2 = N3.frac (14866524285423301087703408709034458143041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af12898993c5ecb1
  have hBridge3 : q11EdgeS000G039082F04AtanDown = N3.frac (11042117423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11042117423 : Int) * (11042117423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (121928357183320160929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F04AtanDown ^ 2) = (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) := pow_two q11EdgeS000G039082F04AtanDown
  have hBridge10 : (q11EdgeS000G039082F04AtanDown ^ 2) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14866524285423301087703408709034458143041 : Int) * (121928357183320160929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1812650883147595775598675811476272165328317116625590621445089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F04AtanP2 * (q11EdgeS000G039082F04AtanDown ^ 2)) = N3.frac (1812650883147595775598675811476272165328317116625590621445089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1812650883147595775598675811476272165328317116625590621445089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1812650883147595775598675811476272165328317116625590621445089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F04AtanP2 * (q11EdgeS000G039082F04AtanDown ^ 2)) = q11EdgeS000G039082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F04AtanDown ^ 2) 2 q11EdgeS000G039082F04AtanP2 q11EdgeS000G039082F04AtanP3 q11EdgeS000G039082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_04f7070221a7cd88 : q11EdgeS000G039082F04AtanP4 = N3.frac (221013544329080793025598464711133430682443950018126036567957201651759834016727681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G039082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F04AtanP4_exact : (q11EdgeS000G039082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G039082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G039082F04AtanP4 = N3.frac (221013544329080793025598464711133430682443950018126036567957201651759834016727681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_04f7070221a7cd88
  have hBridge2 : q11EdgeS000G039082F04AtanP3 = N3.frac (1812650883147595775598675811476272165328317116625590621445089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2b15c0882b3d68bd
  have hBridge3 : q11EdgeS000G039082F04AtanDown = N3.frac (11042117423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11042117423 : Int) * (11042117423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (121928357183320160929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F04AtanDown ^ 2) = (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) := pow_two q11EdgeS000G039082F04AtanDown
  have hBridge10 : (q11EdgeS000G039082F04AtanDown ^ 2) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1812650883147595775598675811476272165328317116625590621445089 : Int) * (121928357183320160929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (221013544329080793025598464711133430682443950018126036567957201651759834016727681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F04AtanP3 * (q11EdgeS000G039082F04AtanDown ^ 2)) = N3.frac (221013544329080793025598464711133430682443950018126036567957201651759834016727681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221013544329080793025598464711133430682443950018126036567957201651759834016727681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (221013544329080793025598464711133430682443950018126036567957201651759834016727681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F04AtanP3 * (q11EdgeS000G039082F04AtanDown ^ 2)) = q11EdgeS000G039082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F04AtanDown ^ 2) 3 q11EdgeS000G039082F04AtanP3 q11EdgeS000G039082F04AtanP4 q11EdgeS000G039082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ddf2d6f3c3e9fd77 : q11EdgeS000G039082F04AtanP5 = N3.frac (26947818375307726927764046056046630178264087580997719069998237934359615771837434048754963958888975649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G039082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F04AtanP5_exact : (q11EdgeS000G039082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G039082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G039082F04AtanP5 = N3.frac (26947818375307726927764046056046630178264087580997719069998237934359615771837434048754963958888975649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ddf2d6f3c3e9fd77
  have hBridge2 : q11EdgeS000G039082F04AtanP4 = N3.frac (221013544329080793025598464711133430682443950018126036567957201651759834016727681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_04f7070221a7cd88
  have hBridge3 : q11EdgeS000G039082F04AtanDown = N3.frac (11042117423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11042117423 : Int) * (11042117423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (121928357183320160929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F04AtanDown ^ 2) = (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) := pow_two q11EdgeS000G039082F04AtanDown
  have hBridge10 : (q11EdgeS000G039082F04AtanDown ^ 2) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221013544329080793025598464711133430682443950018126036567957201651759834016727681 : Int) * (121928357183320160929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (26947818375307726927764046056046630178264087580997719069998237934359615771837434048754963958888975649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F04AtanP4 * (q11EdgeS000G039082F04AtanDown ^ 2)) = N3.frac (26947818375307726927764046056046630178264087580997719069998237934359615771837434048754963958888975649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26947818375307726927764046056046630178264087580997719069998237934359615771837434048754963958888975649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (26947818375307726927764046056046630178264087580997719069998237934359615771837434048754963958888975649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F04AtanP4 * (q11EdgeS000G039082F04AtanDown ^ 2)) = q11EdgeS000G039082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F04AtanDown ^ 2) 4 q11EdgeS000G039082F04AtanP4 q11EdgeS000G039082F04AtanP5 q11EdgeS000G039082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1c4f1ae59bcf0742 : q11EdgeS000G039082F04AtanP6 = N3.frac (3285703224175758914953803639580987214156993308662676800162305326525550992084662506512395606945732371326700649018642217921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G039082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F04AtanP6_exact : (q11EdgeS000G039082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G039082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G039082F04AtanP6 = N3.frac (3285703224175758914953803639580987214156993308662676800162305326525550992084662506512395606945732371326700649018642217921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1c4f1ae59bcf0742
  have hBridge2 : q11EdgeS000G039082F04AtanP5 = N3.frac (26947818375307726927764046056046630178264087580997719069998237934359615771837434048754963958888975649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ddf2d6f3c3e9fd77
  have hBridge3 : q11EdgeS000G039082F04AtanDown = N3.frac (11042117423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11042117423 : Int) * (11042117423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (121928357183320160929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F04AtanDown ^ 2) = (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanDown) := pow_two q11EdgeS000G039082F04AtanDown
  have hBridge10 : (q11EdgeS000G039082F04AtanDown ^ 2) = N3.frac (121928357183320160929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26947818375307726927764046056046630178264087580997719069998237934359615771837434048754963958888975649 : Int) * (121928357183320160929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3285703224175758914953803639580987214156993308662676800162305326525550992084662506512395606945732371326700649018642217921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F04AtanP5 * (q11EdgeS000G039082F04AtanDown ^ 2)) = N3.frac (3285703224175758914953803639580987214156993308662676800162305326525550992084662506512395606945732371326700649018642217921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3285703224175758914953803639580987214156993308662676800162305326525550992084662506512395606945732371326700649018642217921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3285703224175758914953803639580987214156993308662676800162305326525550992084662506512395606945732371326700649018642217921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F04AtanP5 * (q11EdgeS000G039082F04AtanDown ^ 2)) = q11EdgeS000G039082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F04AtanDown ^ 2) 5 q11EdgeS000G039082F04AtanP5 q11EdgeS000G039082F04AtanP6 q11EdgeS000G039082F04AtanP5_exact hBridge19
def q11EdgeS000G039082F04AtanSeries : QI := ⟨((1552681116662478085666606493296582695218226959022582311027002001977233958413424263186987473471982469992009127521063553651107302389235728529762905839690352269977 : Rat) / (45045 * 2 ^ 520)), ((1552681116803097249115590614787334014489726875643692846917902792761039414848172184650384271773591962509303716213103221447700507864712533718945054771552170698087 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G039082F04AtanShifted : QI := ⟨((1552681116662478085666606493296582695218226959022582311027002001977233958413424263186987473471982469992009127521063553651107302389235728529762905839690352269977 : Rat) / (45045 * 2 ^ 520)), ((1552681116803097249115590614787334014489726875643692846917902792761039414848172184650384271773591962509303716213103221447700507864712533718945054771552170698087 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G039082F04AtanPositive : QI := ⟨((4602659553638817654405932710734148912606098986575529964002980987872497990337669468235146172149276329654991773200266739688783733185469205532399127832239709205701855314837405557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4602659553641499752112194272089591142941332660059524713636210340318504640057864893988948066910208833063174801158679438794408389602210575606001566736152823924700830930547343499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G039082F04AtanValue : QI := ⟨((429016769989 : Rat) / 274877906944), ((858033539979 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_347affa73f8ac255 : q11EdgeS000G039082F04AtanSeries.lo = N3.frac (1552681116662478085666606493296582695218226959022582311027002001977233958413424263186987473471982469992009127521063553651107302389235728529762905839690352269977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e17477846992868 : q11EdgeS000G039082F04AtanSeries.hi = N3.frac (1552681116803097249115590614787334014489726875643692846917902792761039414848172184650384271773591962509303716213103221447700507864712533718945054771552170698087) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F04AtanSeries_exact : atser q11EdgeS000G039082F04AtanRatio = q11EdgeS000G039082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G039082F04AtanRatio q11EdgeS000G039082F04AtanDown q11EdgeS000G039082F04AtanUp q11EdgeS000G039082F04AtanH0 q11EdgeS000G039082F04AtanP6 q11EdgeS000G039082F04AtanSeries
    q11EdgeS000G039082F04AtanDown_exact q11EdgeS000G039082F04AtanUp_exact q11EdgeS000G039082F04AtanH0_exact q11EdgeS000G039082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F04AtanDown = N3.frac (11042117423) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G039082F04AtanUp = N3.frac (690132339) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G039082F04AtanH0 = N3.frac (8947195040587027064820039501036400537366262299129467796923161229005463084364245635602409814702172845330868524407908703639653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_681f7113973c3d67
  have hBridge7 : q11EdgeS000G039082F04AtanP6 = N3.frac (3285703224175758914953803639580987214156993308662676800162305326525550992084662506512395606945732371326700649018642217921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1c4f1ae59bcf0742
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (11042117423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11042117423 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G039082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11042117423 : Int) * (8947195040587027064820039501036400537366262299129467796923161229005463084364245635602409814702172845330868524407908703639653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (98795978244645203700221908533942264930858567465605534093122664399039316886041755611137078515709064331385467533086869455452755904974219 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanH0) = N3.frac (98795978244645203700221908533942264930858567465605534093122664399039316886041755611137078515709064331385467533086869455452755904974219) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11042117423 : Int) * (3285703224175758914953803639580987214156993308662676800162305326525550992084662506512395606945732371326700649018642217921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (36281120818478422329058970408738031336983168070878560324890080873873490664372986954235374496924131232921666861634157086308836937583 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanP6) = N3.frac (36281120818478422329058970408738031336983168070878560324890080873873490664372986954235374496924131232921666861634157086308836937583) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (36281120818478422329058970408738031336983168070878560324890080873873490664372986954235374496924131232921666861634157086308836937583 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (36281120818478422329058970408738031336983168070878560324890080873873490664372986954235374496924131232921666861634157086308836937583 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanP6) / (13 : Rat)) = N3.frac (36281120818478422329058970408738031336983168070878560324890080873873490664372986954235374496924131232921666861634157086308836937583) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((98795978244645203700221908533942264930858567465605534093122664399039316886041755611137078515709064331385467533086869455452755904974219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (36281120818478422329058970408738031336983168070878560324890080873873490664372986954235374496924131232921666861634157086308836937583 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1552681116662478085666606493296582695218226959022582311027002001977233958413424263186987473471982469992009127521063553651107302389235728529762905839690352269977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanH0) - ((q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanP6) / (13 : Rat))) = N3.frac (1552681116662478085666606493296582695218226959022582311027002001977233958413424263186987473471982469992009127521063553651107302389235728529762905839690352269977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((98795978244645203700221908533942264930858567465605534093122664399039316886041755611137078515709064331385467533086869455452755904974219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (36281120818478422329058970408738031336983168070878560324890080873873490664372986954235374496924131232921666861634157086308836937583 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1552681116662478085666606744724749967273693699401247243581559167270588689601847314675247929415272774096808720372208817335336746536387079654471513959930329720167 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanH0) + ((q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanP6) / (13 : Rat))) = N3.frac (1552681116662478085666606744724749967273693699401247243581559167270588689601847314675247929415272774096808720372208817335336746536387079654471513959930329720167) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((690132339 : Int) * 1099511627776 - (11042117423 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G039082F04AtanUp - q11EdgeS000G039082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1552681116662478085666606744724749967273693699401247243581559167270588689601847314675247929415272774096808720372208817335336746536387079654471513959930329720167 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1552681116803097249115590614787334014489726875643692846917902792761039414848172184650384271773591962509303716213103221447700507864712533718945054771552170698087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanH0) + ((q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G039082F04AtanUp - q11EdgeS000G039082F04AtanDown)) = N3.frac (1552681116803097249115590614787334014489726875643692846917902792761039414848172184650384271773591962509303716213103221447700507864712533718945054771552170698087) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G039082F04AtanSeries.lo = N3.frac (1552681116662478085666606493296582695218226959022582311027002001977233958413424263186987473471982469992009127521063553651107302389235728529762905839690352269977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_347affa73f8ac255
  have hBridge52 : q11EdgeS000G039082F04AtanSeries.hi = N3.frac (1552681116803097249115590614787334014489726875643692846917902792761039414848172184650384271773591962509303716213103221447700507864712533718945054771552170698087) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e17477846992868
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1552681116662478085666606493296582695218226959022582311027002001977233958413424263186987473471982469992009127521063553651107302389235728529762905839690352269977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1552681116662478085666606493296582695218226959022582311027002001977233958413424263186987473471982469992009127521063553651107302389235728529762905839690352269977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanH0) - ((q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanP6) / (13 : Rat))) = q11EdgeS000G039082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1552681116803097249115590614787334014489726875643692846917902792761039414848172184650384271773591962509303716213103221447700507864712533718945054771552170698087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1552681116803097249115590614787334014489726875643692846917902792761039414848172184650384271773591962509303716213103221447700507864712533718945054771552170698087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanH0) + ((q11EdgeS000G039082F04AtanDown * q11EdgeS000G039082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G039082F04AtanUp - q11EdgeS000G039082F04AtanDown)) = q11EdgeS000G039082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1e8bd968ec2bd782 : q11EdgeS000G039082F04AtanShifted.lo = N3.frac (1552681116662478085666606493296582695218226959022582311027002001977233958413424263186987473471982469992009127521063553651107302389235728529762905839690352269977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_987ab328cd4c9da7 : q11EdgeS000G039082F04AtanShifted.hi = N3.frac (1552681116803097249115590614787334014489726875643692846917902792761039414848172184650384271773591962509303716213103221447700507864712533718945054771552170698087) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F04AtanShifted_exact : atanS q11EdgeS000G039082F04AtanReduced = q11EdgeS000G039082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G039082F04AtanReduced q11EdgeS000G039082F04AtanRatio q11EdgeS000G039082F04AtanIndex q11EdgeS000G039082F04AtanSeries q11EdgeS000G039082F04AtanShifted
    q11EdgeS000G039082F04AtanIndex_exact q11EdgeS000G039082F04AtanRatio_exact q11EdgeS000G039082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F04AtanSeries.lo = N3.frac (1552681116662478085666606493296582695218226959022582311027002001977233958413424263186987473471982469992009127521063553651107302389235728529762905839690352269977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_347affa73f8ac255
  have hBridge5 : q11EdgeS000G039082F04AtanSeries.hi = N3.frac (1552681116803097249115590614787334014489726875643692846917902792761039414848172184650384271773591962509303716213103221447700507864712533718945054771552170698087) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e17477846992868
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1552681116662478085666606493296582695218226959022582311027002001977233958413424263186987473471982469992009127521063553651107302389235728529762905839690352269977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1552681116662478085666606493296582695218226959022582311027002001977233958413424263186987473471982469992009127521063553651107302389235728529762905839690352269977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G039082F04AtanSeries.lo) = N3.frac (1552681116662478085666606493296582695218226959022582311027002001977233958413424263186987473471982469992009127521063553651107302389235728529762905839690352269977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1552681116803097249115590614787334014489726875643692846917902792761039414848172184650384271773591962509303716213103221447700507864712533718945054771552170698087 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1552681116803097249115590614787334014489726875643692846917902792761039414848172184650384271773591962509303716213103221447700507864712533718945054771552170698087 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G039082F04AtanSeries.hi) = N3.frac (1552681116803097249115590614787334014489726875643692846917902792761039414848172184650384271773591962509303716213103221447700507864712533718945054771552170698087) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G039082F04AtanShifted.lo = N3.frac (1552681116662478085666606493296582695218226959022582311027002001977233958413424263186987473471982469992009127521063553651107302389235728529762905839690352269977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e8bd968ec2bd782
  have hBridge17 : q11EdgeS000G039082F04AtanShifted.hi = N3.frac (1552681116803097249115590614787334014489726875643692846917902792761039414848172184650384271773591962509303716213103221447700507864712533718945054771552170698087) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_987ab328cd4c9da7
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1552681116662478085666606493296582695218226959022582311027002001977233958413424263186987473471982469992009127521063553651107302389235728529762905839690352269977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1552681116662478085666606493296582695218226959022582311027002001977233958413424263186987473471982469992009127521063553651107302389235728529762905839690352269977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G039082F04AtanSeries.lo) = q11EdgeS000G039082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1552681116803097249115590614787334014489726875643692846917902792761039414848172184650384271773591962509303716213103221447700507864712533718945054771552170698087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1552681116803097249115590614787334014489726875643692846917902792761039414848172184650384271773591962509303716213103221447700507864712533718945054771552170698087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G039082F04AtanSeries.hi) = q11EdgeS000G039082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G039082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1d03f39a183628d4 : q11EdgeS000G039082F04AtanPositive.lo = N3.frac (4602659553638817654405932710734148912606098986575529964002980987872497990337669468235146172149276329654991773200266739688783733185469205532399127832239709205701855314837405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_162fd812a283f1af : q11EdgeS000G039082F04AtanPositive.hi = N3.frac (4602659553641499752112194272089591142941332660059524713636210340318504640057864893988948066910208833063174801158679438794408389602210575606001566736152823924700830930547343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F04AtanPositive_exact : atanP q11EdgeS000G039082F04AtanMagnitude = q11EdgeS000G039082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G039082F04AtanMagnitude q11EdgeS000G039082F04AtanReduced q11EdgeS000G039082F04AtanShifted q11EdgeS000G039082F04AtanPositive
    q11EdgeS000G039082F04AtanReduced_exact q11EdgeS000G039082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F04AtanMagnitude = N3.frac (34551974647959391881301) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (1 : Int) * 346996749850000000000 < (34551974647959391881301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34204977898109391881300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G039082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G039082F04AtanShifted.lo = N3.frac (1552681116662478085666606493296582695218226959022582311027002001977233958413424263186987473471982469992009127521063553651107302389235728529762905839690352269977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e8bd968ec2bd782
  have hBridge24 : q11EdgeS000G039082F04AtanShifted.hi = N3.frac (1552681116803097249115590614787334014489726875643692846917902792761039414848172184650384271773591962509303716213103221447700507864712533718945054771552170698087) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_987ab328cd4c9da7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1552681116803097249115590614787334014489726875643692846917902792761039414848172184650384271773591962509303716213103221447700507864712533718945054771552170698087 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4602659553638817654405932710734148912606098986575529964002980987872497990337669468235146172149276329654991773200266739688783733185469205532399127832239709205701855314837405557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082F04AtanShifted.hi) = N3.frac (4602659553638817654405932710734148912606098986575529964002980987872497990337669468235146172149276329654991773200266739688783733185469205532399127832239709205701855314837405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1552681116662478085666606493296582695218226959022582311027002001977233958413424263186987473471982469992009127521063553651107302389235728529762905839690352269977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4602659553641499752112194272089591142941332660059524713636210340318504640057864893988948066910208833063174801158679438794408389602210575606001566736152823924700830930547343499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082F04AtanShifted.lo) = N3.frac (4602659553641499752112194272089591142941332660059524713636210340318504640057864893988948066910208833063174801158679438794408389602210575606001566736152823924700830930547343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G039082F04AtanPositive.lo = N3.frac (4602659553638817654405932710734148912606098986575529964002980987872497990337669468235146172149276329654991773200266739688783733185469205532399127832239709205701855314837405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d03f39a183628d4
  have hBridge46 : q11EdgeS000G039082F04AtanPositive.hi = N3.frac (4602659553641499752112194272089591142941332660059524713636210340318504640057864893988948066910208833063174801158679438794408389602210575606001566736152823924700830930547343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_162fd812a283f1af
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4602659553638817654405932710734148912606098986575529964002980987872497990337669468235146172149276329654991773200266739688783733185469205532399127832239709205701855314837405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4602659553638817654405932710734148912606098986575529964002980987872497990337669468235146172149276329654991773200266739688783733185469205532399127832239709205701855314837405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082F04AtanShifted.hi) = q11EdgeS000G039082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4602659553641499752112194272089591142941332660059524713636210340318504640057864893988948066910208833063174801158679438794408389602210575606001566736152823924700830930547343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4602659553641499752112194272089591142941332660059524713636210340318504640057864893988948066910208833063174801158679438794408389602210575606001566736152823924700830930547343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082F04AtanShifted.lo) = q11EdgeS000G039082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G039082F04AtanValue_exact : atanI q11EdgeS000G039082F04AtanArgument = q11EdgeS000G039082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G039082F04AtanArgument q11EdgeS000G039082F04AtanMagnitude q11EdgeS000G039082F04AtanPositive q11EdgeS000G039082F04AtanValue
    q11EdgeS000G039082F04AtanMagnitude_exact q11EdgeS000G039082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F04AtanArgument = N3.frac (34551974647959391881301) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (0 : Int) * 346996749850000000000 ≤ (34551974647959391881301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34551974647959391881301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G039082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082F04AtanPositive.lo = N3.frac (4602659553638817654405932710734148912606098986575529964002980987872497990337669468235146172149276329654991773200266739688783733185469205532399127832239709205701855314837405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d03f39a183628d4
  have hBridge10 : q11EdgeS000G039082F04AtanPositive.hi = N3.frac (4602659553641499752112194272089591142941332660059524713636210340318504640057864893988948066910208833063174801158679438794408389602210575606001566736152823924700830930547343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_162fd812a283f1af
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1716067079956 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4602659553638817654405932710734148912606098986575529964002980987872497990337669468235146172149276329654991773200266739688783733185469205532399127832239709205701855314837405557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1375886181401247648413125689980563767716240980857641892974778322350320645920938045386786761754182257316762950784554742011017434091444823366490294738095847360112748749737951232 rfl
  have hInt13 : (4602659553638817654405932710734148912606098986575529964002980987872497990337669468235146172149276329654991773200266739688783733185469205532399127832239709205701855314837405557 : Int) * 1099511627776 < ((1716067079956 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1573111417252386562281756907891420308515731838422555175870718871167486291260033261107551264422224797860470862945964125961186392330743327235253375767172991039887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G039082F04AtanPositive.lo) = N3.frac (1716067079956) 1099511627776 := root129_rdn_cert (1716067079956 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1716067079958 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4602659553641499752112194272089591142941332660059524713636210340318504640057864893988948066910208833063174801158679438794408389602210575606001566736152823924700830930547343499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1375886197613538671259826684333282189199424413847029111580459713604841220132039868118391929575764031230393963869101208090840834896287200289844644993615521465878453218101428223 rfl
  have hInt17 : (4602659553641499752112194272089591142941332660059524713636210340318504640057864893988948066910208833063174801158679438794408389602210575606001566736152823924700830930547343499 : Int) * 1099511627776 ≤ (1716067079958 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1573111401040095539435055913538701887032548405433167957265037479912965717048931438375946096600643023946839849861417659881362991525900950311899025511653316934121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G039082F04AtanPositive.hi) = N3.frac (1716067079958) 1099511627776 := root129_rup_cert (1716067079958 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G039082F04AtanValue.lo = N3.frac (429016769989) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G039082F04AtanValue.hi = N3.frac (858033539979) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716067079956 : Int) * 274877906944 = (429016769989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G039082F04AtanPositive.lo) = q11EdgeS000G039082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716067079958 : Int) * 549755813888 = (858033539979 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G039082F04AtanPositive.hi) = q11EdgeS000G039082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G039082F04 : EV := ⟨⟨((3597543569849 : Rat) / 549755813888), ((1798771784981 : Rat) / 274877906944)⟩, ⟨((4248863058121 : Rat) / 2199023255552), ((2124431529093 : Rat) / 1099511627776)⟩, ⟨((429016769989 : Rat) / 274877906944), ((858033539979 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G039082F04AtU_exact : edge q11EdgeS000G039082F04U q11EdgeS000G039082Y = q11EdgeS000G039082F04 := by
  refine q11Edge082_exact q11EdgeS000G039082F04U q11EdgeS000G039082Y q11EdgeS000G039082F04LogArgument q11EdgeS000G039082F04AtanArgument q11EdgeS000G039082F04LogValue q11EdgeS000G039082F04AtanValue q11EdgeS000G039082F04
    q11EdgeS000G039082F04LogArgument_exact q11EdgeS000G039082F04AtanArgument_exact q11EdgeS000G039082F04LogValue_exact q11EdgeS000G039082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F04U = N3.frac (34551974647959391881301) (5004592084224422245000) := rfl
  have hBridge5 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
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
  have hInt17 : 0 < (5004592084224422245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5004592084224422244999 rfl
  have hInt18 : (0 : Int) * 5004592084224422245000 ≤ (34551974647959391881301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34551974647959391881301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G039082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000918416844884449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000918416844884448 rfl
  have hInt22 : (0 : Int) * 1000918416844884449 ≤ (69399349970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69399349970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G039082F04LogValue.lo = N3.frac (4248863058121) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G039082F04LogValue.hi = N3.frac (2124431529093) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4248863058121 : Int) * (2199023255552 : Int) = (4248863058121 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F04LogValue.lo) = N3.frac (4248863058121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2124431529093 : Int) * (1099511627776 : Int) = (2124431529093 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F04LogValue.hi) = N3.frac (2124431529093) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G039082F04AtanValue.lo = N3.frac (429016769989) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G039082F04AtanValue.hi = N3.frac (858033539979) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4248863058121 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049839802569 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F04LogValue.lo) - (1 : Rat)) = N3.frac (2049839802569) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11005214377760957986186188554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34551974647959391881301 : Int) * (2049839802569 : Int) * (11005214377760957986186188554240000 : Int) = (70826012890742173132695343322862269 : Int) * 5004592084224422245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F04LogValue.lo) - (1 : Rat))) = N3.frac (70826012890742173132695343322862269) (11005214377760957986186188554240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149455933156437106676989952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (69399349970000000 : Int) * (429016769989 : Int) * (2149455933156437106676989952 : Int) = (232605351277075031643203125 : Int) * 1000918416844884449 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G039082Y * q11EdgeS000G039082F04AtanValue.lo) = N3.frac (232605351277075031643203125) (2149455933156437106676989952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11005214377760957986186188554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149455933156437106676989952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11005214377760957986186188554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70826012890742173132695343322862269 : Int) * 2149455933156437106676989952 + (232605351277075031643203125 : Int) * 11005214377760957986186188554240000) * (11005214377760957986186188554240000 : Int) = (72016952289280797294708543322862269 : Int) * 11005214377760957986186188554240000 * 2149455933156437106676989952 := rfl
  have hBridge57 : ((q11EdgeS000G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F04AtanValue.lo)) = N3.frac (72016952289280797294708543322862269) (11005214377760957986186188554240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2124431529093 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024919901317 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F04LogValue.hi) - (1 : Rat)) = N3.frac (1024919901317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5502607188880478993093094277120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34551974647959391881301 : Int) * (1024919901317 : Int) * (5502607188880478993093094277120000 : Int) = (35413006446494025742406351897573417 : Int) * 5004592084224422245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F04LogValue.hi) - (1 : Rat))) = N3.frac (35413006446494025742406351897573417) (5502607188880478993093094277120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4298911866312874213353979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (69399349970000000 : Int) * (858033539979 : Int) * (4298911866312874213353979904 : Int) = (465210702554692245708046875 : Int) * 1000918416844884449 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G039082Y * q11EdgeS000G039082F04AtanValue.hi) = N3.frac (465210702554692245708046875) (4298911866312874213353979904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5502607188880478993093094277120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4298911866312874213353979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5502607188880478993093094277120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((35413006446494025742406351897573417 : Int) * 4298911866312874213353979904 + (465210702554692245708046875 : Int) * 5502607188880478993093094277120000) * (5502607188880478993093094277120000 : Int) = (36008476145764031816912651897573417 : Int) * 5502607188880478993093094277120000 * 4298911866312874213353979904 := rfl
  have hBridge77 : ((q11EdgeS000G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F04AtanValue.hi)) = N3.frac (36008476145764031816912651897573417) (5502607188880478993093094277120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11005214377760957986186188554240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7195087139698 : Int) * 11005214377760957986186188554240000 ≤ (72016952289280797294708543322862269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6263011439354060014921773423263744 rfl
  have hInt80 : (72016952289280797294708543322862269 : Int) * 1099511627776 < ((7195087139698 : Int)+1) * 11005214377760957986186188554240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4742202938406897971264415130976255 rfl
  have hBridge81 : (rdn ((q11EdgeS000G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F04AtanValue.lo))) = N3.frac (7195087139698) 1099511627776 := root129_rdn_cert (7195087139698 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5502607188880478993093094277120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7195087139924 : Int)-1) * 5502607188880478993093094277120000 < (36008476145764031816912651897573417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492623505810121064262972674670591 rfl
  have hInt84 : (36008476145764031816912651897573417 : Int) * 1099511627776 ≤ (7195087139924 : Int) * 5502607188880478993093094277120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5009983683070357928830121602449408 rfl
  have hBridge85 : (rup ((q11EdgeS000G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F04AtanValue.hi))) = N3.frac (7195087139924) 1099511627776 := root129_rup_cert (7195087139924 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G039082F04.g.lo = N3.frac (3597543569849) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7195087139698 : Int) * 549755813888 = (3597543569849 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F04AtanValue.lo))) = q11EdgeS000G039082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G039082F04.g.hi = N3.frac (1798771784981) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7195087139924 : Int) * 274877906944 = (1798771784981 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F04AtanValue.hi))) = q11EdgeS000G039082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G039082F04.l.lo = N3.frac (4248863058121) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4248863058121 : Int) * 2199023255552 = (4248863058121 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F04LogValue.lo) = q11EdgeS000G039082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G039082F04.l.hi = N3.frac (2124431529093) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2124431529093 : Int) * 1099511627776 = (2124431529093 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F04LogValue.hi) = q11EdgeS000G039082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G039082F04.a.lo = N3.frac (429016769989) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (429016769989 : Int) * 274877906944 = (429016769989 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G039082F04AtanValue.lo = q11EdgeS000G039082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G039082F04.a.hi = N3.frac (858033539979) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (858033539979 : Int) * 549755813888 = (858033539979 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G039082F04AtanValue.hi = q11EdgeS000G039082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G039082F04_exact : edge (q11EdgeS000G039082X + frequencyEdge 4) q11EdgeS000G039082Y = q11EdgeS000G039082F04 := by
  rw [q11EdgeS000G039082F04U_exact]
  exact q11EdgeS000G039082F04AtU_exact

end Li2Lean.P0.Q11Data
end
