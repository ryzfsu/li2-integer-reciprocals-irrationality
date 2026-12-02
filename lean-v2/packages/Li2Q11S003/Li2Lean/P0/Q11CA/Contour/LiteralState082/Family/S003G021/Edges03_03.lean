/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G021.Coordinates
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
def q11EdgeS003G021082P03U : Rat := ((2207620044103164992199 : Rat) / 1274677445687351661250)
def q11EdgeS003G021082P03LogArgument : Rat := ((5035350000287361203697281339127419730855601 : Rat) / 1624802590544031344229763318723134751562500)
def q11EdgeS003G021082P03AtanArgument : Rat := ((2207620044103164992199 : Rat) / 402198633962500000000)
theorem q11EdgeS003G021082P03U_exact : q11EdgeS003G021082X - pinnedEdge 3 = q11EdgeS003G021082P03U := by
  have hBridge1 : q11EdgeS003G021082X = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1274677445687351661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12017173790631039121921 : Int) * 32 - (20 : Int) * 5098709782749406645000) * (1274677445687351661250 : Int) = (2207620044103164992199 : Int) * 5098709782749406645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G021082X - pinnedEdge 3) = N3.frac (2207620044103164992199) (1274677445687351661250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G021082P03U = N3.frac (2207620044103164992199) (1274677445687351661250) := rfl
  have hInt9 : (1274677445687351661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1274677445687351661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2207620044103164992199 : Int) * 1274677445687351661250 = (2207620044103164992199 : Int) * 1274677445687351661250 := rfl
  have hBridge12 : (q11EdgeS003G021082X - pinnedEdge 3) = q11EdgeS003G021082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G021082P03LogArgument_exact : q11EdgeS003G021082P03U ^ 2 + q11EdgeS003G021082Y ^ 2 = q11EdgeS003G021082P03LogArgument := by
  have hBridge1 : q11EdgeS003G021082P03U = N3.frac (2207620044103164992199) (1274677445687351661250) := rfl
  have hInt2 : (1274677445687351661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1274677445687351661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1624802590544031344229763318723134751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2207620044103164992199 : Int) * (2207620044103164992199 : Int) * (1624802590544031344229763318723134751562500 : Int) = (4873586259126060145245875089127419730855601 : Int) * 1274677445687351661250 * 1274677445687351661250 := rfl
  have hBridge6 : (q11EdgeS003G021082P03U * q11EdgeS003G021082P03U) = N3.frac (4873586259126060145245875089127419730855601) (1624802590544031344229763318723134751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P03U ^ 2) = (q11EdgeS003G021082P03U * q11EdgeS003G021082P03U) := pow_two q11EdgeS003G021082P03U
  have hBridge8 : (q11EdgeS003G021082P03U ^ 2) = N3.frac (4873586259126060145245875089127419730855601) (1624802590544031344229763318723134751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt10 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1039873657948180060307048523982806241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (321758907170000000 : Int) * (321758907170000000 : Int) * (1039873657948180060307048523982806241 : Int) = (103528794343232677408900000000000000 : Int) * 1019741956549881329 * 1019741956549881329 := rfl
  have hBridge14 : (q11EdgeS003G021082Y * q11EdgeS003G021082Y) = N3.frac (103528794343232677408900000000000000) (1039873657948180060307048523982806241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G021082Y ^ 2) = (q11EdgeS003G021082Y * q11EdgeS003G021082Y) := pow_two q11EdgeS003G021082Y
  have hBridge16 : (q11EdgeS003G021082Y ^ 2) = N3.frac (103528794343232677408900000000000000) (1039873657948180060307048523982806241) := hBridge15.trans hBridge14
  have hInt17 : (1624802590544031344229763318723134751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1039873657948180060307048523982806241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1624802590544031344229763318723134751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4873586259126060145245875089127419730855601 : Int) * 1039873657948180060307048523982806241 + (103528794343232677408900000000000000 : Int) * 1624802590544031344229763318723134751562500) * (1624802590544031344229763318723134751562500 : Int) = (5035350000287361203697281339127419730855601 : Int) * 1624802590544031344229763318723134751562500 * 1039873657948180060307048523982806241 := rfl
  have hBridge21 : ((q11EdgeS003G021082P03U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = N3.frac (5035350000287361203697281339127419730855601) (1624802590544031344229763318723134751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G021082P03LogArgument = N3.frac (5035350000287361203697281339127419730855601) (1624802590544031344229763318723134751562500) := rfl
  have hInt23 : (1624802590544031344229763318723134751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1624802590544031344229763318723134751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5035350000287361203697281339127419730855601 : Int) * 1624802590544031344229763318723134751562500 = (5035350000287361203697281339127419730855601 : Int) * 1624802590544031344229763318723134751562500 := rfl
  have hBridge26 : ((q11EdgeS003G021082P03U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = q11EdgeS003G021082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G021082P03AtanArgument_exact : q11EdgeS003G021082P03U / q11EdgeS003G021082Y = q11EdgeS003G021082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G021082P03U = N3.frac (2207620044103164992199) (1274677445687351661250) := rfl
  have hBridge2 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt3 : (1274677445687351661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (402198633962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321758907170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2207620044103164992199 : Int) * 1019741956549881329 * (402198633962500000000 : Int) = (2207620044103164992199 : Int) * 1274677445687351661250 * (321758907170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G021082P03U / q11EdgeS003G021082Y) = N3.frac (2207620044103164992199) (402198633962500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G021082P03AtanArgument = N3.frac (2207620044103164992199) (402198633962500000000) := rfl
  have hInt10 : (402198633962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (402198633962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2207620044103164992199 : Int) * 402198633962500000000 = (2207620044103164992199 : Int) * 402198633962500000000 := rfl
  have hBridge13 : (q11EdgeS003G021082P03U / q11EdgeS003G021082Y) = q11EdgeS003G021082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G021082P03LogK : Int := 2
def q11EdgeS003G021082P03LogDown : Rat := ((851861313407 : Rat) / 1099511627776)
def q11EdgeS003G021082P03LogUp : Rat := ((6655166511 : Rat) / 8589934592)
def q11EdgeS003G021082P03LogY : Rat := ((-247650314369 : Rat) / 1951372941183)
theorem q11EdgeS003G021082P03LogK_exact : logRed q11EdgeS003G021082P03LogArgument = q11EdgeS003G021082P03LogK := by
  have hBridge1 : q11EdgeS003G021082P03LogArgument = N3.frac (5035350000287361203697281339127419730855601) (1624802590544031344229763318723134751562500) := rfl
  have hInt2 : (1624802590544031344229763318723134751562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-359519279539152715717874159883174557995599 : Int) * 5035350000287361203697281339127419730855601 + (1114169447332454964808210938704390204506792 : Int) * 1624802590544031344229763318723134751562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G021082P03LogArgument.num = (5035350000287361203697281339127419730855601 : Int) ∧ q11EdgeS003G021082P03LogArgument.den = (1624802590544031344229763318723134751562500 : Nat) := N3.canonical hInt2 (-359519279539152715717874159883174557995599) (1114169447332454964808210938704390204506792) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5035350000287361203697281339127419730855601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5035350000287361203697281339127419730855601 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5035350000287361203697281339127419730855601 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1624802590544031344229763318723134751562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1624802590544031344229763318723134751562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1624802590544031344229763318723134751562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1624802590544031344229763318723134751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3249605181088062688459526637446269503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5035350000287361203697281339127419730855601 : Int) * 1 * (3249605181088062688459526637446269503125000 : Int) = (5035350000287361203697281339127419730855601 : Int) * 1624802590544031344229763318723134751562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G021082P03LogArgument / pow2z (1 : Int)) = N3.frac (5035350000287361203697281339127419730855601) (3249605181088062688459526637446269503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3249605181088062688459526637446269503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3249605181088062688459526637446269503124999 rfl
  have hInt41 : (4 : Int) * 3249605181088062688459526637446269503125000 < (5035350000287361203697281339127419730855601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2107629276509832857253737467597181180066802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G021082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G021082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G021082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5035350000287361203697281339127419730855601 : Int) - (Nat.log2 1624802590544031344229763318723134751562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G021082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G021082P03LogDown_exact : rdn (q11EdgeS003G021082P03LogArgument / pow2z q11EdgeS003G021082P03LogK) = q11EdgeS003G021082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G021082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G021082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P03LogArgument = N3.frac (5035350000287361203697281339127419730855601) (1624802590544031344229763318723134751562500) := rfl
  have hInt10 : (1624802590544031344229763318723134751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5035350000287361203697281339127419730855601 : Int) * 1 * (6499210362176125376919053274892539006250000 : Int) = (5035350000287361203697281339127419730855601 : Int) * 1624802590544031344229763318723134751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P03LogArgument / pow2z q11EdgeS003G021082P03LogK) = N3.frac (5035350000287361203697281339127419730855601) (6499210362176125376919053274892539006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6499210362176125376919053274892539006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (851861313407 : Int) * 6499210362176125376919053274892539006250000 ≤ (5035350000287361203697281339127419730855601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6100266596300868856855453098718086923023376 rfl
  have hInt18 : (5035350000287361203697281339127419730855601 : Int) * 1099511627776 < ((851861313407 : Int)+1) * 6499210362176125376919053274892539006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398943765875256520063600176174452083226623 rfl
  have hBridge19 : (rdn (q11EdgeS003G021082P03LogArgument / pow2z q11EdgeS003G021082P03LogK)) = N3.frac (851861313407) 1099511627776 := root129_rdn_cert (851861313407 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082P03LogDown = N3.frac (851861313407) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (851861313407 : Int) * 1099511627776 = (851861313407 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G021082P03LogArgument / pow2z q11EdgeS003G021082P03LogK)) = q11EdgeS003G021082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082P03LogUp_exact : rup (q11EdgeS003G021082P03LogArgument / pow2z q11EdgeS003G021082P03LogK) = q11EdgeS003G021082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G021082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G021082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P03LogArgument = N3.frac (5035350000287361203697281339127419730855601) (1624802590544031344229763318723134751562500) := rfl
  have hInt10 : (1624802590544031344229763318723134751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5035350000287361203697281339127419730855601 : Int) * 1 * (6499210362176125376919053274892539006250000 : Int) = (5035350000287361203697281339127419730855601 : Int) * 1624802590544031344229763318723134751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P03LogArgument / pow2z q11EdgeS003G021082P03LogK) = N3.frac (5035350000287361203697281339127419730855601) (6499210362176125376919053274892539006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6499210362176125376919053274892539006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((851861313408 : Int)-1) * 6499210362176125376919053274892539006250000 < (5035350000287361203697281339127419730855601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6100266596300868856855453098718086923023375 rfl
  have hInt18 : (5035350000287361203697281339127419730855601 : Int) * 1099511627776 ≤ (851861313408 : Int) * 6499210362176125376919053274892539006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 398943765875256520063600176174452083226624 rfl
  have hBridge19 : (rup (q11EdgeS003G021082P03LogArgument / pow2z q11EdgeS003G021082P03LogK)) = N3.frac (851861313408) 1099511627776 := root129_rup_cert (851861313408 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082P03LogUp = N3.frac (6655166511) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (851861313408 : Int) * 8589934592 = (6655166511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G021082P03LogArgument / pow2z q11EdgeS003G021082P03LogK)) = q11EdgeS003G021082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082P03LogY_exact : logCoordinate q11EdgeS003G021082P03LogDown = q11EdgeS003G021082P03LogY := by
  have hBridge1 : q11EdgeS003G021082P03LogDown = N3.frac (851861313407) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((851861313407 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-247650314369 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G021082P03LogDown - (1 : Rat)) = N3.frac (-247650314369) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((851861313407 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1951372941183 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G021082P03LogDown + (1 : Rat)) = N3.frac (1951372941183) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-247650314369 : Int) * 1099511627776 * (1951372941183 : Int) = (-247650314369 : Int) * 1099511627776 * (1951372941183 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G021082P03LogDown - (1 : Rat)) / (q11EdgeS003G021082P03LogDown + (1 : Rat))) = N3.frac (-247650314369) (1951372941183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G021082P03LogDown = ((q11EdgeS003G021082P03LogDown - (1 : Rat)) / (q11EdgeS003G021082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G021082P03LogDown = N3.frac (-247650314369) (1951372941183) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G021082P03LogY = N3.frac (-247650314369) (1951372941183) := rfl
  have hInt23 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-247650314369 : Int) * 1951372941183 = (-247650314369 : Int) * 1951372941183 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G021082P03LogDown = q11EdgeS003G021082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G021082P03LogH0 : Rat := ((309892870008388059705777071918942053658752751255429080243615174857919241399660411039788059358782105166108218116481711610301708 : Rat) / 308221915267589129000181889961272896904323565569985335291663987297609650236331572318004189264814415433208954578281060660532865)
def q11EdgeS003G021082P03LogH1 : Rat := ((27245006734760966596472904790827183326426091932421182783149356092126027166314162512693139135707642763 : Rat) / 80943682346585080202148604943650575084881117055986290865861083137040878879005665754868629694642406785)
def q11EdgeS003G021082P03LogH2 : Rat := ((4300935414552274063413797688579204542719288726979140066828765790014858069088 : Rat) / 21257020955621281611732020321362478066966312655355332356837825124442955560065)
def q11EdgeS003G021082P03LogH3 : Rat := ((161521851301857486937749133624385912532203686729015 : Rat) / 1116482291904985940925277498584081438787954556746317)
def q11EdgeS003G021082P03LogH4 : Rat := ((4715377335028521389183092 : Rat) / 41886419911393111751834379)
def q11EdgeS003G021082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082P03LogP1 : Rat := ((61330678207064527868161 : Rat) / 3807856355581191977439489)
def q11EdgeS003G021082P03LogP2 : Rat := ((3761452089338499810684136187580423403397521921 : Rat) / 14499770024740077154873733747845213490752656581121)
def q11EdgeS003G021082P03LogP3 : Rat := ((230692407682510065869713929749744087085711526165038469860992395457281 : Rat) / 55213041443172160030472780055486956018094318585338525602176169154397287169)
def q11EdgeS003G021082P03LogP4 : Rat := ((14148521820388965561162479285702954971916434741033791264887448331775272915465858003675530241 : Rat) / 210243330770350857667918454399092402817873031314250106145093722433872412672741988973684752453616641)
def q11EdgeS003G021082P03LogP5 : Rat := ((867738438871906472355960284805221009016865314927694773738498180369034886912495744916348343434026079155813016556801 : Rat) / 800576403292439296104368545353955576374866404077883987770555811162622468146315772254556335752764715410932349553976780936449)
def q11EdgeS003G021082P03LogP6 : Rat := ((53218986962353429260245699724275989373849675378524469317738654301275769692059903780230815454441210407029739916744327320844951965095912961 : Rat) / 3048479945405446480043673135250142672903215332876516138587173145308570213976470606874871595647742346863693001333360852473066256681073407146652034561)
theorem q11EdgeS003G021082P03LogH6_exact : hsum (q11EdgeS003G021082P03LogY ^ 2) 6 0 = q11EdgeS003G021082P03LogH6 := by
  have hBridge1 : q11EdgeS003G021082P03LogY = N3.frac (-247650314369) (1951372941183) := rfl
  have hInt2 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247650314369 : Int) * (-247650314369 : Int) * (3807856355581191977439489 : Int) = (61330678207064527868161 : Int) * 1951372941183 * 1951372941183 := rfl
  have hBridge6 : (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) = N3.frac (61330678207064527868161) (3807856355581191977439489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P03LogY ^ 2) = (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) := pow_two q11EdgeS003G021082P03LogY
  have hBridge8 : (q11EdgeS003G021082P03LogY ^ 2) = N3.frac (61330678207064527868161) (3807856355581191977439489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G021082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G021082P03LogH5_exact : hsum (q11EdgeS003G021082P03LogY ^ 2) 5 1 = q11EdgeS003G021082P03LogH5 := by
  have hBridge1 : q11EdgeS003G021082P03LogY = N3.frac (-247650314369) (1951372941183) := rfl
  have hInt2 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247650314369 : Int) * (-247650314369 : Int) * (3807856355581191977439489 : Int) = (61330678207064527868161 : Int) * 1951372941183 * 1951372941183 := rfl
  have hBridge6 : (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) = N3.frac (61330678207064527868161) (3807856355581191977439489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P03LogY ^ 2) = (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) := pow_two q11EdgeS003G021082P03LogY
  have hBridge8 : (q11EdgeS003G021082P03LogY ^ 2) = N3.frac (61330678207064527868161) (3807856355581191977439489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61330678207064527868161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3807856355581191977439489 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G021082P03LogY ^ 2) * q11EdgeS003G021082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082P03LogY ^ 2) * q11EdgeS003G021082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082P03LogY ^ 2) * q11EdgeS003G021082P03LogH6)) = q11EdgeS003G021082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P03LogY ^ 2) 5 0 q11EdgeS003G021082P03LogH6 q11EdgeS003G021082P03LogH5 q11EdgeS003G021082P03LogH6_exact hBridge32
theorem q11EdgeS003G021082P03LogH4_exact : hsum (q11EdgeS003G021082P03LogY ^ 2) 4 2 = q11EdgeS003G021082P03LogH4 := by
  have hBridge1 : q11EdgeS003G021082P03LogY = N3.frac (-247650314369) (1951372941183) := rfl
  have hInt2 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247650314369 : Int) * (-247650314369 : Int) * (3807856355581191977439489 : Int) = (61330678207064527868161 : Int) * 1951372941183 * 1951372941183 := rfl
  have hBridge6 : (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) = N3.frac (61330678207064527868161) (3807856355581191977439489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P03LogY ^ 2) = (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) := pow_two q11EdgeS003G021082P03LogY
  have hBridge8 : (q11EdgeS003G021082P03LogY ^ 2) = N3.frac (61330678207064527868161) (3807856355581191977439489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P03LogH4 = N3.frac (4715377335028521389183092) (41886419911393111751834379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41886419911393111751834379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61330678207064527868161 : Int) * (1 : Int) * (41886419911393111751834379 : Int) = (61330678207064527868161 : Int) * 3807856355581191977439489 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G021082P03LogY ^ 2) * q11EdgeS003G021082P03LogH5) = N3.frac (61330678207064527868161) (41886419911393111751834379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41886419911393111751834379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41886419911393111751834379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41886419911393111751834379 + (61330678207064527868161 : Int) * 9) * (41886419911393111751834379 : Int) = (4715377335028521389183092 : Int) * 9 * 41886419911393111751834379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082P03LogY ^ 2) * q11EdgeS003G021082P03LogH5)) = N3.frac (4715377335028521389183092) (41886419911393111751834379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41886419911393111751834379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41886419911393111751834379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4715377335028521389183092 : Int) * 41886419911393111751834379 = (4715377335028521389183092 : Int) * 41886419911393111751834379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082P03LogY ^ 2) * q11EdgeS003G021082P03LogH5)) = q11EdgeS003G021082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P03LogY ^ 2) 4 1 q11EdgeS003G021082P03LogH5 q11EdgeS003G021082P03LogH4 q11EdgeS003G021082P03LogH5_exact hBridge32
theorem q11EdgeS003G021082P03LogH3_exact : hsum (q11EdgeS003G021082P03LogY ^ 2) 3 3 = q11EdgeS003G021082P03LogH3 := by
  have hBridge1 : q11EdgeS003G021082P03LogY = N3.frac (-247650314369) (1951372941183) := rfl
  have hInt2 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247650314369 : Int) * (-247650314369 : Int) * (3807856355581191977439489 : Int) = (61330678207064527868161 : Int) * 1951372941183 * 1951372941183 := rfl
  have hBridge6 : (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) = N3.frac (61330678207064527868161) (3807856355581191977439489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P03LogY ^ 2) = (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) := pow_two q11EdgeS003G021082P03LogY
  have hBridge8 : (q11EdgeS003G021082P03LogY ^ 2) = N3.frac (61330678207064527868161) (3807856355581191977439489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P03LogH3 = N3.frac (161521851301857486937749133624385912532203686729015) (1116482291904985940925277498584081438787954556746317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P03LogH4 = N3.frac (4715377335028521389183092) (41886419911393111751834379) := rfl
  have hInt19 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41886419911393111751834379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (159497470272140848703611071226297348398279222392331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61330678207064527868161 : Int) * (4715377335028521389183092 : Int) * (159497470272140848703611071226297348398279222392331 : Int) = (289197289959519747734008914012652019132066333812 : Int) * 3807856355581191977439489 * 41886419911393111751834379 := rfl
  have hBridge23 : ((q11EdgeS003G021082P03LogY ^ 2) * q11EdgeS003G021082P03LogH4) = N3.frac (289197289959519747734008914012652019132066333812) (159497470272140848703611071226297348398279222392331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159497470272140848703611071226297348398279222392331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1116482291904985940925277498584081438787954556746317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 159497470272140848703611071226297348398279222392331 + (289197289959519747734008914012652019132066333812 : Int) * 7) * (1116482291904985940925277498584081438787954556746317 : Int) = (161521851301857486937749133624385912532203686729015 : Int) * 7 * 159497470272140848703611071226297348398279222392331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082P03LogY ^ 2) * q11EdgeS003G021082P03LogH4)) = N3.frac (161521851301857486937749133624385912532203686729015) (1116482291904985940925277498584081438787954556746317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1116482291904985940925277498584081438787954556746317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1116482291904985940925277498584081438787954556746317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161521851301857486937749133624385912532203686729015 : Int) * 1116482291904985940925277498584081438787954556746317 = (161521851301857486937749133624385912532203686729015 : Int) * 1116482291904985940925277498584081438787954556746317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082P03LogY ^ 2) * q11EdgeS003G021082P03LogH4)) = q11EdgeS003G021082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P03LogY ^ 2) 3 2 q11EdgeS003G021082P03LogH4 q11EdgeS003G021082P03LogH3 q11EdgeS003G021082P03LogH4_exact hBridge32
theorem q11EdgeS003G021082P03LogH2_exact : hsum (q11EdgeS003G021082P03LogY ^ 2) 2 4 = q11EdgeS003G021082P03LogH2 := by
  have hBridge1 : q11EdgeS003G021082P03LogY = N3.frac (-247650314369) (1951372941183) := rfl
  have hInt2 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247650314369 : Int) * (-247650314369 : Int) * (3807856355581191977439489 : Int) = (61330678207064527868161 : Int) * 1951372941183 * 1951372941183 := rfl
  have hBridge6 : (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) = N3.frac (61330678207064527868161) (3807856355581191977439489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P03LogY ^ 2) = (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) := pow_two q11EdgeS003G021082P03LogY
  have hBridge8 : (q11EdgeS003G021082P03LogY ^ 2) = N3.frac (61330678207064527868161) (3807856355581191977439489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P03LogH2 = N3.frac (4300935414552274063413797688579204542719288726979140066828765790014858069088) (21257020955621281611732020321362478066966312655355332356837825124442955560065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P03LogH3 = N3.frac (161521851301857486937749133624385912532203686729015) (1116482291904985940925277498584081438787954556746317) := rfl
  have hInt19 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1116482291904985940925277498584081438787954556746317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4251404191124256322346404064272495613393262531071066471367565024888591112013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61330678207064527868161 : Int) * (161521851301857486937749133624385912532203686729015 : Int) * (4251404191124256322346404064272495613393262531071066471367565024888591112013 : Int) = (9906244685603548213478724861341785865205239181614719092240153025253391415 : Int) * 3807856355581191977439489 * 1116482291904985940925277498584081438787954556746317 := rfl
  have hBridge23 : ((q11EdgeS003G021082P03LogY ^ 2) * q11EdgeS003G021082P03LogH3) = N3.frac (9906244685603548213478724861341785865205239181614719092240153025253391415) (4251404191124256322346404064272495613393262531071066471367565024888591112013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4251404191124256322346404064272495613393262531071066471367565024888591112013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21257020955621281611732020321362478066966312655355332356837825124442955560065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4251404191124256322346404064272495613393262531071066471367565024888591112013 + (9906244685603548213478724861341785865205239181614719092240153025253391415 : Int) * 5) * (21257020955621281611732020321362478066966312655355332356837825124442955560065 : Int) = (4300935414552274063413797688579204542719288726979140066828765790014858069088 : Int) * 5 * 4251404191124256322346404064272495613393262531071066471367565024888591112013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082P03LogY ^ 2) * q11EdgeS003G021082P03LogH3)) = N3.frac (4300935414552274063413797688579204542719288726979140066828765790014858069088) (21257020955621281611732020321362478066966312655355332356837825124442955560065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21257020955621281611732020321362478066966312655355332356837825124442955560065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21257020955621281611732020321362478066966312655355332356837825124442955560065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4300935414552274063413797688579204542719288726979140066828765790014858069088 : Int) * 21257020955621281611732020321362478066966312655355332356837825124442955560065 = (4300935414552274063413797688579204542719288726979140066828765790014858069088 : Int) * 21257020955621281611732020321362478066966312655355332356837825124442955560065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082P03LogY ^ 2) * q11EdgeS003G021082P03LogH3)) = q11EdgeS003G021082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P03LogY ^ 2) 2 3 q11EdgeS003G021082P03LogH3 q11EdgeS003G021082P03LogH2 q11EdgeS003G021082P03LogH3_exact hBridge32
theorem q11EdgeS003G021082P03LogH1_exact : hsum (q11EdgeS003G021082P03LogY ^ 2) 1 5 = q11EdgeS003G021082P03LogH1 := by
  have hBridge1 : q11EdgeS003G021082P03LogY = N3.frac (-247650314369) (1951372941183) := rfl
  have hInt2 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247650314369 : Int) * (-247650314369 : Int) * (3807856355581191977439489 : Int) = (61330678207064527868161 : Int) * 1951372941183 * 1951372941183 := rfl
  have hBridge6 : (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) = N3.frac (61330678207064527868161) (3807856355581191977439489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P03LogY ^ 2) = (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) := pow_two q11EdgeS003G021082P03LogY
  have hBridge8 : (q11EdgeS003G021082P03LogY ^ 2) = N3.frac (61330678207064527868161) (3807856355581191977439489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P03LogH1 = N3.frac (27245006734760966596472904790827183326426091932421182783149356092126027166314162512693139135707642763) (80943682346585080202148604943650575084881117055986290865861083137040878879005665754868629694642406785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P03LogH2 = N3.frac (4300935414552274063413797688579204542719288726979140066828765790014858069088) (21257020955621281611732020321362478066966312655355332356837825124442955560065) := rfl
  have hInt19 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21257020955621281611732020321362478066966312655355332356837825124442955560065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80943682346585080202148604943650575084881117055986290865861083137040878879005665754868629694642406785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61330678207064527868161 : Int) * (4300935414552274063413797688579204542719288726979140066828765790014858069088 : Int) * (80943682346585080202148604943650575084881117055986290865861083137040878879005665754868629694642406785 : Int) = (263779285899273195756703142943658298132386247092419161195661713112400873312273927736929237493507168 : Int) * 3807856355581191977439489 * 21257020955621281611732020321362478066966312655355332356837825124442955560065 := rfl
  have hBridge23 : ((q11EdgeS003G021082P03LogY ^ 2) * q11EdgeS003G021082P03LogH2) = N3.frac (263779285899273195756703142943658298132386247092419161195661713112400873312273927736929237493507168) (80943682346585080202148604943650575084881117055986290865861083137040878879005665754868629694642406785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80943682346585080202148604943650575084881117055986290865861083137040878879005665754868629694642406785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80943682346585080202148604943650575084881117055986290865861083137040878879005665754868629694642406785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80943682346585080202148604943650575084881117055986290865861083137040878879005665754868629694642406785 + (263779285899273195756703142943658298132386247092419161195661713112400873312273927736929237493507168 : Int) * 3) * (80943682346585080202148604943650575084881117055986290865861083137040878879005665754868629694642406785 : Int) = (27245006734760966596472904790827183326426091932421182783149356092126027166314162512693139135707642763 : Int) * 3 * 80943682346585080202148604943650575084881117055986290865861083137040878879005665754868629694642406785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082P03LogY ^ 2) * q11EdgeS003G021082P03LogH2)) = N3.frac (27245006734760966596472904790827183326426091932421182783149356092126027166314162512693139135707642763) (80943682346585080202148604943650575084881117055986290865861083137040878879005665754868629694642406785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80943682346585080202148604943650575084881117055986290865861083137040878879005665754868629694642406785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80943682346585080202148604943650575084881117055986290865861083137040878879005665754868629694642406785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27245006734760966596472904790827183326426091932421182783149356092126027166314162512693139135707642763 : Int) * 80943682346585080202148604943650575084881117055986290865861083137040878879005665754868629694642406785 = (27245006734760966596472904790827183326426091932421182783149356092126027166314162512693139135707642763 : Int) * 80943682346585080202148604943650575084881117055986290865861083137040878879005665754868629694642406785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082P03LogY ^ 2) * q11EdgeS003G021082P03LogH2)) = q11EdgeS003G021082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P03LogY ^ 2) 1 4 q11EdgeS003G021082P03LogH2 q11EdgeS003G021082P03LogH1 q11EdgeS003G021082P03LogH2_exact hBridge32
theorem q11EdgeS003G021082P03LogH0_exact : hsum (q11EdgeS003G021082P03LogY ^ 2) 0 6 = q11EdgeS003G021082P03LogH0 := by
  have hBridge1 : q11EdgeS003G021082P03LogY = N3.frac (-247650314369) (1951372941183) := rfl
  have hInt2 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247650314369 : Int) * (-247650314369 : Int) * (3807856355581191977439489 : Int) = (61330678207064527868161 : Int) * 1951372941183 * 1951372941183 := rfl
  have hBridge6 : (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) = N3.frac (61330678207064527868161) (3807856355581191977439489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P03LogY ^ 2) = (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) := pow_two q11EdgeS003G021082P03LogY
  have hBridge8 : (q11EdgeS003G021082P03LogY ^ 2) = N3.frac (61330678207064527868161) (3807856355581191977439489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P03LogH0 = N3.frac (309892870008388059705777071918942053658752751255429080243615174857919241399660411039788059358782105166108218116481711610301708) (308221915267589129000181889961272896904323565569985335291663987297609650236331572318004189264814415433208954578281060660532865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P03LogH1 = N3.frac (27245006734760966596472904790827183326426091932421182783149356092126027166314162512693139135707642763) (80943682346585080202148604943650575084881117055986290865861083137040878879005665754868629694642406785) := rfl
  have hInt19 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80943682346585080202148604943650575084881117055986290865861083137040878879005665754868629694642406785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (308221915267589129000181889961272896904323565569985335291663987297609650236331572318004189264814415433208954578281060660532865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61330678207064527868161 : Int) * (27245006734760966596472904790827183326426091932421182783149356092126027166314162512693139135707642763 : Int) * (308221915267589129000181889961272896904323565569985335291663987297609650236331572318004189264814415433208954578281060660532865 : Int) = (1670954740798930705595181957669156754429185685443744951951187560309591163328838721783870093967689732899263538200650949768843 : Int) * 3807856355581191977439489 * 80943682346585080202148604943650575084881117055986290865861083137040878879005665754868629694642406785 := rfl
  have hBridge23 : ((q11EdgeS003G021082P03LogY ^ 2) * q11EdgeS003G021082P03LogH1) = N3.frac (1670954740798930705595181957669156754429185685443744951951187560309591163328838721783870093967689732899263538200650949768843) (308221915267589129000181889961272896904323565569985335291663987297609650236331572318004189264814415433208954578281060660532865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (308221915267589129000181889961272896904323565569985335291663987297609650236331572318004189264814415433208954578281060660532865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (308221915267589129000181889961272896904323565569985335291663987297609650236331572318004189264814415433208954578281060660532865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 308221915267589129000181889961272896904323565569985335291663987297609650236331572318004189264814415433208954578281060660532865 + (1670954740798930705595181957669156754429185685443744951951187560309591163328838721783870093967689732899263538200650949768843 : Int) * 1) * (308221915267589129000181889961272896904323565569985335291663987297609650236331572318004189264814415433208954578281060660532865 : Int) = (309892870008388059705777071918942053658752751255429080243615174857919241399660411039788059358782105166108218116481711610301708 : Int) * 1 * 308221915267589129000181889961272896904323565569985335291663987297609650236331572318004189264814415433208954578281060660532865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082P03LogY ^ 2) * q11EdgeS003G021082P03LogH1)) = N3.frac (309892870008388059705777071918942053658752751255429080243615174857919241399660411039788059358782105166108218116481711610301708) (308221915267589129000181889961272896904323565569985335291663987297609650236331572318004189264814415433208954578281060660532865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (308221915267589129000181889961272896904323565569985335291663987297609650236331572318004189264814415433208954578281060660532865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (308221915267589129000181889961272896904323565569985335291663987297609650236331572318004189264814415433208954578281060660532865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (309892870008388059705777071918942053658752751255429080243615174857919241399660411039788059358782105166108218116481711610301708 : Int) * 308221915267589129000181889961272896904323565569985335291663987297609650236331572318004189264814415433208954578281060660532865 = (309892870008388059705777071918942053658752751255429080243615174857919241399660411039788059358782105166108218116481711610301708 : Int) * 308221915267589129000181889961272896904323565569985335291663987297609650236331572318004189264814415433208954578281060660532865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082P03LogY ^ 2) * q11EdgeS003G021082P03LogH1)) = q11EdgeS003G021082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P03LogY ^ 2) 0 5 q11EdgeS003G021082P03LogH1 q11EdgeS003G021082P03LogH0 q11EdgeS003G021082P03LogH1_exact hBridge32
theorem q11EdgeS003G021082P03LogP0_exact : (q11EdgeS003G021082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G021082P03LogP0 := by
  have hBridge1 : q11EdgeS003G021082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G021082P03LogP1_exact : (q11EdgeS003G021082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G021082P03LogP1 := by
  have hBridge1 : q11EdgeS003G021082P03LogP1 = N3.frac (61330678207064527868161) (3807856355581191977439489) := rfl
  have hBridge2 : q11EdgeS003G021082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082P03LogY = N3.frac (-247650314369) (1951372941183) := rfl
  have hInt4 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-247650314369 : Int) * (-247650314369 : Int) * (3807856355581191977439489 : Int) = (61330678207064527868161 : Int) * 1951372941183 * 1951372941183 := rfl
  have hBridge8 : (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) = N3.frac (61330678207064527868161) (3807856355581191977439489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P03LogY ^ 2) = (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) := pow_two q11EdgeS003G021082P03LogY
  have hBridge10 : (q11EdgeS003G021082P03LogY ^ 2) = N3.frac (61330678207064527868161) (3807856355581191977439489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (61330678207064527868161 : Int) * (3807856355581191977439489 : Int) = (61330678207064527868161 : Int) * 1 * 3807856355581191977439489 := rfl
  have hBridge15 : (q11EdgeS003G021082P03LogP0 * (q11EdgeS003G021082P03LogY ^ 2)) = N3.frac (61330678207064527868161) (3807856355581191977439489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61330678207064527868161 : Int) * 3807856355581191977439489 = (61330678207064527868161 : Int) * 3807856355581191977439489 := rfl
  have hBridge19 : (q11EdgeS003G021082P03LogP0 * (q11EdgeS003G021082P03LogY ^ 2)) = q11EdgeS003G021082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P03LogY ^ 2) 0 q11EdgeS003G021082P03LogP0 q11EdgeS003G021082P03LogP1 q11EdgeS003G021082P03LogP0_exact hBridge19
theorem q11EdgeS003G021082P03LogP2_exact : (q11EdgeS003G021082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G021082P03LogP2 := by
  have hBridge1 : q11EdgeS003G021082P03LogP2 = N3.frac (3761452089338499810684136187580423403397521921) (14499770024740077154873733747845213490752656581121) := rfl
  have hBridge2 : q11EdgeS003G021082P03LogP1 = N3.frac (61330678207064527868161) (3807856355581191977439489) := rfl
  have hBridge3 : q11EdgeS003G021082P03LogY = N3.frac (-247650314369) (1951372941183) := rfl
  have hInt4 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-247650314369 : Int) * (-247650314369 : Int) * (3807856355581191977439489 : Int) = (61330678207064527868161 : Int) * 1951372941183 * 1951372941183 := rfl
  have hBridge8 : (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) = N3.frac (61330678207064527868161) (3807856355581191977439489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P03LogY ^ 2) = (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) := pow_two q11EdgeS003G021082P03LogY
  have hBridge10 : (q11EdgeS003G021082P03LogY ^ 2) = N3.frac (61330678207064527868161) (3807856355581191977439489) := hBridge9.trans hBridge8
  have hInt11 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14499770024740077154873733747845213490752656581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61330678207064527868161 : Int) * (61330678207064527868161 : Int) * (14499770024740077154873733747845213490752656581121 : Int) = (3761452089338499810684136187580423403397521921 : Int) * 3807856355581191977439489 * 3807856355581191977439489 := rfl
  have hBridge15 : (q11EdgeS003G021082P03LogP1 * (q11EdgeS003G021082P03LogY ^ 2)) = N3.frac (3761452089338499810684136187580423403397521921) (14499770024740077154873733747845213490752656581121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14499770024740077154873733747845213490752656581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14499770024740077154873733747845213490752656581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3761452089338499810684136187580423403397521921 : Int) * 14499770024740077154873733747845213490752656581121 = (3761452089338499810684136187580423403397521921 : Int) * 14499770024740077154873733747845213490752656581121 := rfl
  have hBridge19 : (q11EdgeS003G021082P03LogP1 * (q11EdgeS003G021082P03LogY ^ 2)) = q11EdgeS003G021082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P03LogY ^ 2) 1 q11EdgeS003G021082P03LogP1 q11EdgeS003G021082P03LogP2 q11EdgeS003G021082P03LogP1_exact hBridge19
theorem q11EdgeS003G021082P03LogP3_exact : (q11EdgeS003G021082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G021082P03LogP3 := by
  have hBridge1 : q11EdgeS003G021082P03LogP3 = N3.frac (230692407682510065869713929749744087085711526165038469860992395457281) (55213041443172160030472780055486956018094318585338525602176169154397287169) := rfl
  have hBridge2 : q11EdgeS003G021082P03LogP2 = N3.frac (3761452089338499810684136187580423403397521921) (14499770024740077154873733747845213490752656581121) := rfl
  have hBridge3 : q11EdgeS003G021082P03LogY = N3.frac (-247650314369) (1951372941183) := rfl
  have hInt4 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-247650314369 : Int) * (-247650314369 : Int) * (3807856355581191977439489 : Int) = (61330678207064527868161 : Int) * 1951372941183 * 1951372941183 := rfl
  have hBridge8 : (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) = N3.frac (61330678207064527868161) (3807856355581191977439489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P03LogY ^ 2) = (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) := pow_two q11EdgeS003G021082P03LogY
  have hBridge10 : (q11EdgeS003G021082P03LogY ^ 2) = N3.frac (61330678207064527868161) (3807856355581191977439489) := hBridge9.trans hBridge8
  have hInt11 : (14499770024740077154873733747845213490752656581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55213041443172160030472780055486956018094318585338525602176169154397287169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3761452089338499810684136187580423403397521921 : Int) * (61330678207064527868161 : Int) * (55213041443172160030472780055486956018094318585338525602176169154397287169 : Int) = (230692407682510065869713929749744087085711526165038469860992395457281 : Int) * 14499770024740077154873733747845213490752656581121 * 3807856355581191977439489 := rfl
  have hBridge15 : (q11EdgeS003G021082P03LogP2 * (q11EdgeS003G021082P03LogY ^ 2)) = N3.frac (230692407682510065869713929749744087085711526165038469860992395457281) (55213041443172160030472780055486956018094318585338525602176169154397287169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55213041443172160030472780055486956018094318585338525602176169154397287169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55213041443172160030472780055486956018094318585338525602176169154397287169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (230692407682510065869713929749744087085711526165038469860992395457281 : Int) * 55213041443172160030472780055486956018094318585338525602176169154397287169 = (230692407682510065869713929749744087085711526165038469860992395457281 : Int) * 55213041443172160030472780055486956018094318585338525602176169154397287169 := rfl
  have hBridge19 : (q11EdgeS003G021082P03LogP2 * (q11EdgeS003G021082P03LogY ^ 2)) = q11EdgeS003G021082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P03LogY ^ 2) 2 q11EdgeS003G021082P03LogP2 q11EdgeS003G021082P03LogP3 q11EdgeS003G021082P03LogP2_exact hBridge19
theorem q11EdgeS003G021082P03LogP4_exact : (q11EdgeS003G021082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G021082P03LogP4 := by
  have hBridge1 : q11EdgeS003G021082P03LogP4 = N3.frac (14148521820388965561162479285702954971916434741033791264887448331775272915465858003675530241) (210243330770350857667918454399092402817873031314250106145093722433872412672741988973684752453616641) := rfl
  have hBridge2 : q11EdgeS003G021082P03LogP3 = N3.frac (230692407682510065869713929749744087085711526165038469860992395457281) (55213041443172160030472780055486956018094318585338525602176169154397287169) := rfl
  have hBridge3 : q11EdgeS003G021082P03LogY = N3.frac (-247650314369) (1951372941183) := rfl
  have hInt4 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-247650314369 : Int) * (-247650314369 : Int) * (3807856355581191977439489 : Int) = (61330678207064527868161 : Int) * 1951372941183 * 1951372941183 := rfl
  have hBridge8 : (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) = N3.frac (61330678207064527868161) (3807856355581191977439489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P03LogY ^ 2) = (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) := pow_two q11EdgeS003G021082P03LogY
  have hBridge10 : (q11EdgeS003G021082P03LogY ^ 2) = N3.frac (61330678207064527868161) (3807856355581191977439489) := hBridge9.trans hBridge8
  have hInt11 : (55213041443172160030472780055486956018094318585338525602176169154397287169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210243330770350857667918454399092402817873031314250106145093722433872412672741988973684752453616641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (230692407682510065869713929749744087085711526165038469860992395457281 : Int) * (61330678207064527868161 : Int) * (210243330770350857667918454399092402817873031314250106145093722433872412672741988973684752453616641 : Int) = (14148521820388965561162479285702954971916434741033791264887448331775272915465858003675530241 : Int) * 55213041443172160030472780055486956018094318585338525602176169154397287169 * 3807856355581191977439489 := rfl
  have hBridge15 : (q11EdgeS003G021082P03LogP3 * (q11EdgeS003G021082P03LogY ^ 2)) = N3.frac (14148521820388965561162479285702954971916434741033791264887448331775272915465858003675530241) (210243330770350857667918454399092402817873031314250106145093722433872412672741988973684752453616641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210243330770350857667918454399092402817873031314250106145093722433872412672741988973684752453616641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210243330770350857667918454399092402817873031314250106145093722433872412672741988973684752453616641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14148521820388965561162479285702954971916434741033791264887448331775272915465858003675530241 : Int) * 210243330770350857667918454399092402817873031314250106145093722433872412672741988973684752453616641 = (14148521820388965561162479285702954971916434741033791264887448331775272915465858003675530241 : Int) * 210243330770350857667918454399092402817873031314250106145093722433872412672741988973684752453616641 := rfl
  have hBridge19 : (q11EdgeS003G021082P03LogP3 * (q11EdgeS003G021082P03LogY ^ 2)) = q11EdgeS003G021082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P03LogY ^ 2) 3 q11EdgeS003G021082P03LogP3 q11EdgeS003G021082P03LogP4 q11EdgeS003G021082P03LogP3_exact hBridge19
theorem q11EdgeS003G021082P03LogP5_exact : (q11EdgeS003G021082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G021082P03LogP5 := by
  have hBridge1 : q11EdgeS003G021082P03LogP5 = N3.frac (867738438871906472355960284805221009016865314927694773738498180369034886912495744916348343434026079155813016556801) (800576403292439296104368545353955576374866404077883987770555811162622468146315772254556335752764715410932349553976780936449) := rfl
  have hBridge2 : q11EdgeS003G021082P03LogP4 = N3.frac (14148521820388965561162479285702954971916434741033791264887448331775272915465858003675530241) (210243330770350857667918454399092402817873031314250106145093722433872412672741988973684752453616641) := rfl
  have hBridge3 : q11EdgeS003G021082P03LogY = N3.frac (-247650314369) (1951372941183) := rfl
  have hInt4 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-247650314369 : Int) * (-247650314369 : Int) * (3807856355581191977439489 : Int) = (61330678207064527868161 : Int) * 1951372941183 * 1951372941183 := rfl
  have hBridge8 : (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) = N3.frac (61330678207064527868161) (3807856355581191977439489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P03LogY ^ 2) = (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) := pow_two q11EdgeS003G021082P03LogY
  have hBridge10 : (q11EdgeS003G021082P03LogY ^ 2) = N3.frac (61330678207064527868161) (3807856355581191977439489) := hBridge9.trans hBridge8
  have hInt11 : (210243330770350857667918454399092402817873031314250106145093722433872412672741988973684752453616641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (800576403292439296104368545353955576374866404077883987770555811162622468146315772254556335752764715410932349553976780936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14148521820388965561162479285702954971916434741033791264887448331775272915465858003675530241 : Int) * (61330678207064527868161 : Int) * (800576403292439296104368545353955576374866404077883987770555811162622468146315772254556335752764715410932349553976780936449 : Int) = (867738438871906472355960284805221009016865314927694773738498180369034886912495744916348343434026079155813016556801 : Int) * 210243330770350857667918454399092402817873031314250106145093722433872412672741988973684752453616641 * 3807856355581191977439489 := rfl
  have hBridge15 : (q11EdgeS003G021082P03LogP4 * (q11EdgeS003G021082P03LogY ^ 2)) = N3.frac (867738438871906472355960284805221009016865314927694773738498180369034886912495744916348343434026079155813016556801) (800576403292439296104368545353955576374866404077883987770555811162622468146315772254556335752764715410932349553976780936449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (800576403292439296104368545353955576374866404077883987770555811162622468146315772254556335752764715410932349553976780936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (800576403292439296104368545353955576374866404077883987770555811162622468146315772254556335752764715410932349553976780936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (867738438871906472355960284805221009016865314927694773738498180369034886912495744916348343434026079155813016556801 : Int) * 800576403292439296104368545353955576374866404077883987770555811162622468146315772254556335752764715410932349553976780936449 = (867738438871906472355960284805221009016865314927694773738498180369034886912495744916348343434026079155813016556801 : Int) * 800576403292439296104368545353955576374866404077883987770555811162622468146315772254556335752764715410932349553976780936449 := rfl
  have hBridge19 : (q11EdgeS003G021082P03LogP4 * (q11EdgeS003G021082P03LogY ^ 2)) = q11EdgeS003G021082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P03LogY ^ 2) 4 q11EdgeS003G021082P03LogP4 q11EdgeS003G021082P03LogP5 q11EdgeS003G021082P03LogP4_exact hBridge19
theorem q11EdgeS003G021082P03LogP6_exact : (q11EdgeS003G021082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G021082P03LogP6 := by
  have hBridge1 : q11EdgeS003G021082P03LogP6 = N3.frac (53218986962353429260245699724275989373849675378524469317738654301275769692059903780230815454441210407029739916744327320844951965095912961) (3048479945405446480043673135250142672903215332876516138587173145308570213976470606874871595647742346863693001333360852473066256681073407146652034561) := rfl
  have hBridge2 : q11EdgeS003G021082P03LogP5 = N3.frac (867738438871906472355960284805221009016865314927694773738498180369034886912495744916348343434026079155813016556801) (800576403292439296104368545353955576374866404077883987770555811162622468146315772254556335752764715410932349553976780936449) := rfl
  have hBridge3 : q11EdgeS003G021082P03LogY = N3.frac (-247650314369) (1951372941183) := rfl
  have hInt4 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-247650314369 : Int) * (-247650314369 : Int) * (3807856355581191977439489 : Int) = (61330678207064527868161 : Int) * 1951372941183 * 1951372941183 := rfl
  have hBridge8 : (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) = N3.frac (61330678207064527868161) (3807856355581191977439489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P03LogY ^ 2) = (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) := pow_two q11EdgeS003G021082P03LogY
  have hBridge10 : (q11EdgeS003G021082P03LogY ^ 2) = N3.frac (61330678207064527868161) (3807856355581191977439489) := hBridge9.trans hBridge8
  have hInt11 : (800576403292439296104368545353955576374866404077883987770555811162622468146315772254556335752764715410932349553976780936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3048479945405446480043673135250142672903215332876516138587173145308570213976470606874871595647742346863693001333360852473066256681073407146652034561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (867738438871906472355960284805221009016865314927694773738498180369034886912495744916348343434026079155813016556801 : Int) * (61330678207064527868161 : Int) * (3048479945405446480043673135250142672903215332876516138587173145308570213976470606874871595647742346863693001333360852473066256681073407146652034561 : Int) = (53218986962353429260245699724275989373849675378524469317738654301275769692059903780230815454441210407029739916744327320844951965095912961 : Int) * 800576403292439296104368545353955576374866404077883987770555811162622468146315772254556335752764715410932349553976780936449 * 3807856355581191977439489 := rfl
  have hBridge15 : (q11EdgeS003G021082P03LogP5 * (q11EdgeS003G021082P03LogY ^ 2)) = N3.frac (53218986962353429260245699724275989373849675378524469317738654301275769692059903780230815454441210407029739916744327320844951965095912961) (3048479945405446480043673135250142672903215332876516138587173145308570213976470606874871595647742346863693001333360852473066256681073407146652034561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3048479945405446480043673135250142672903215332876516138587173145308570213976470606874871595647742346863693001333360852473066256681073407146652034561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3048479945405446480043673135250142672903215332876516138587173145308570213976470606874871595647742346863693001333360852473066256681073407146652034561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53218986962353429260245699724275989373849675378524469317738654301275769692059903780230815454441210407029739916744327320844951965095912961 : Int) * 3048479945405446480043673135250142672903215332876516138587173145308570213976470606874871595647742346863693001333360852473066256681073407146652034561 = (53218986962353429260245699724275989373849675378524469317738654301275769692059903780230815454441210407029739916744327320844951965095912961 : Int) * 3048479945405446480043673135250142672903215332876516138587173145308570213976470606874871595647742346863693001333360852473066256681073407146652034561 := rfl
  have hBridge19 : (q11EdgeS003G021082P03LogP5 * (q11EdgeS003G021082P03LogY ^ 2)) = q11EdgeS003G021082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P03LogY ^ 2) 5 q11EdgeS003G021082P03LogP5 q11EdgeS003G021082P03LogP6 q11EdgeS003G021082P03LogP5_exact hBridge19
def q11EdgeS003G021082P03LogPositive : QI := ⟨((1243653986491 : Rat) / 1099511627776), ((1243653986503 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G021082P03LogPositive_exact : logPos q11EdgeS003G021082P03LogArgument q11EdgeS003G021082P03LogK = q11EdgeS003G021082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G021082P03LogArgument q11EdgeS003G021082P03LogK q11EdgeS003G021082P03LogDown q11EdgeS003G021082P03LogUp q11EdgeS003G021082P03LogY q11EdgeS003G021082P03LogH0 q11EdgeS003G021082P03LogP6 q11EdgeS003G021082P03LogPositive
    q11EdgeS003G021082P03LogDown_exact q11EdgeS003G021082P03LogUp_exact q11EdgeS003G021082P03LogY_exact q11EdgeS003G021082P03LogH0_exact q11EdgeS003G021082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P03LogDown = N3.frac (851861313407) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G021082P03LogUp = N3.frac (6655166511) (8589934592) := rfl
  have hBridge6 : q11EdgeS003G021082P03LogY = N3.frac (-247650314369) (1951372941183) := rfl
  have hBridge7 : q11EdgeS003G021082P03LogH0 = N3.frac (309892870008388059705777071918942053658752751255429080243615174857919241399660411039788059358782105166108218116481711610301708) (308221915267589129000181889961272896904323565569985335291663987297609650236331572318004189264814415433208954578281060660532865) := rfl
  have hBridge8 : q11EdgeS003G021082P03LogP6 = N3.frac (53218986962353429260245699724275989373849675378524469317738654301275769692059903780230815454441210407029739916744327320844951965095912961) (3048479945405446480043673135250142672903215332876516138587173145308570213976470606874871595647742346863693001333360852473066256681073407146652034561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (851861313407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 851861313406 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G021082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1951372941183 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1951372941182 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-247650314369 : Int) * 1 < (0 : Int) * 1951372941183 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247650314368 rfl
  have hBridge16 : q11EdgeS003G021082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G021082P03LogY) = N3.frac (247650314369) (1951372941183) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-247650314369) (1951372941183))
  have hInt18 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (308221915267589129000181889961272896904323565569985335291663987297609650236331572318004189264814415433208954578281060660532865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (601455905332772811130682134755700754798692611895399837554272764035097695127114251318586699790196300298557784787232966753568853503083479295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-247650314369 : Int) * (309892870008388059705777071918942053658752751255429080243615174857919241399660411039788059358782105166108218116481711610301708 : Int) * (601455905332772811130682134755700754798692611895399837554272764035097695127114251318586699790196300298557784787232966753568853503083479295 : Int) = (-76745066678288954653081633506158321674484585496850671140315825158622605041839900363847271067334820905358319180821116940530415205137642252 : Int) * 1951372941183 * 308221915267589129000181889961272896904323565569985335291663987297609650236331572318004189264814415433208954578281060660532865 := rfl
  have hBridge22 : (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogH0) = N3.frac (-76745066678288954653081633506158321674484585496850671140315825158622605041839900363847271067334820905358319180821116940530415205137642252) (601455905332772811130682134755700754798692611895399837554272764035097695127114251318586699790196300298557784787232966753568853503083479295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (601455905332772811130682134755700754798692611895399837554272764035097695127114251318586699790196300298557784787232966753568853503083479295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (601455905332772811130682134755700754798692611895399837554272764035097695127114251318586699790196300298557784787232966753568853503083479295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-76745066678288954653081633506158321674484585496850671140315825158622605041839900363847271067334820905358319180821116940530415205137642252 : Int) * (601455905332772811130682134755700754798692611895399837554272764035097695127114251318586699790196300298557784787232966753568853503083479295 : Int) = (-153490133356577909306163267012316643348969170993701342280631650317245210083679800727694542134669641810716638361642233881060830410275284504 : Int) * 1 * 601455905332772811130682134755700754798692611895399837554272764035097695127114251318586699790196300298557784787232966753568853503083479295 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogH0)) = N3.frac (-153490133356577909306163267012316643348969170993701342280631650317245210083679800727694542134669641810716638361642233881060830410275284504) (601455905332772811130682134755700754798692611895399837554272764035097695127114251318586699790196300298557784787232966753568853503083479295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3048479945405446480043673135250142672903215332876516138587173145308570213976470606874871595647742346863693001333360852473066256681073407146652034561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5948721277203217365190116960223753862043524421612829693105218098798457696543733102095167125654599285413183587609053107348639460590178238513289232492769536225663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (247650314369 : Int) * (53218986962353429260245699724275989373849675378524469317738654301275769692059903780230815454441210407029739916744327320844951965095912961 : Int) * (5948721277203217365190116960223753862043524421612829693105218098798457696543733102095167125654599285413183587609053107348639460590178238513289232492769536225663 : Int) = (13179698851626539124385050650897325389352375575240183897896872685893958402001077494354052934673589354529789537914040548004687880862707160028711636609 : Int) * 1951372941183 * 3048479945405446480043673135250142672903215332876516138587173145308570213976470606874871595647742346863693001333360852473066256681073407146652034561 := rfl
  have hBridge32 : ((-q11EdgeS003G021082P03LogY) * q11EdgeS003G021082P03LogP6) = N3.frac (13179698851626539124385050650897325389352375575240183897896872685893958402001077494354052934673589354529789537914040548004687880862707160028711636609) (5948721277203217365190116960223753862043524421612829693105218098798457696543733102095167125654599285413183587609053107348639460590178238513289232492769536225663) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1951372941183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-247650314369 : Int) * (-247650314369 : Int) * (3807856355581191977439489 : Int) = (61330678207064527868161 : Int) * 1951372941183 * 1951372941183 := rfl
  have hBridge37 : (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) = N3.frac (61330678207064527868161) (3807856355581191977439489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G021082P03LogY ^ 2) = (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogY) := pow_two q11EdgeS003G021082P03LogY
  have hBridge39 : (q11EdgeS003G021082P03LogY ^ 2) = N3.frac (61330678207064527868161) (3807856355581191977439489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3807856355581191977439489 - (61330678207064527868161 : Int) * 1) * (3807856355581191977439489 : Int) = (3746525677374127449571328 : Int) * 1 * 3807856355581191977439489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G021082P03LogY ^ 2)) = N3.frac (3746525677374127449571328) (3807856355581191977439489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5948721277203217365190116960223753862043524421612829693105218098798457696543733102095167125654599285413183587609053107348639460590178238513289232492769536225663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3807856355581191977439489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5852909073084508390650224435829221655390331846187598716467304519863441845833997190524798596502889899205532430730594612939340105776333550881978388030889211723776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3746525677374127449571328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13179698851626539124385050650897325389352375575240183897896872685893958402001077494354052934673589354529789537914040548004687880862707160028711636609 : Int) * 3807856355581191977439489 * (5852909073084508390650224435829221655390331846187598716467304519863441845833997190524798596502889899205532430730594612939340105776333550881978388030889211723776 : Int) = (13179698851626539124385050650897325389352375575240183897896872685893958402001077494354052934673589354529789537914040548004687880862707160028711636609 : Int) * 5948721277203217365190116960223753862043524421612829693105218098798457696543733102095167125654599285413183587609053107348639460590178238513289232492769536225663 * (3746525677374127449571328 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G021082P03LogY) * q11EdgeS003G021082P03LogP6) / ((1 : Rat) - (q11EdgeS003G021082P03LogY ^ 2))) = N3.frac (13179698851626539124385050650897325389352375575240183897896872685893958402001077494354052934673589354529789537914040548004687880862707160028711636609) (5852909073084508390650224435829221655390331846187598716467304519863441845833997190524798596502889899205532430730594612939340105776333550881978388030889211723776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5852909073084508390650224435829221655390331846187598716467304519863441845833997190524798596502889899205532430730594612939340105776333550881978388030889211723776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2926454536542254195325112217914610827695165923093799358233652259931720922916998595262399298251444949602766215365297306469670052888166775440989194015444605861888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13179698851626539124385050650897325389352375575240183897896872685893958402001077494354052934673589354529789537914040548004687880862707160028711636609 : Int) * (2926454536542254195325112217914610827695165923093799358233652259931720922916998595262399298251444949602766215365297306469670052888166775440989194015444605861888 : Int) = (13179698851626539124385050650897325389352375575240183897896872685893958402001077494354052934673589354529789537914040548004687880862707160028711636609 : Int) * 1 * 5852909073084508390650224435829221655390331846187598716467304519863441845833997190524798596502889899205532430730594612939340105776333550881978388030889211723776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G021082P03LogY) * q11EdgeS003G021082P03LogP6) / ((1 : Rat) - (q11EdgeS003G021082P03LogY ^ 2)))) = N3.frac (13179698851626539124385050650897325389352375575240183897896872685893958402001077494354052934673589354529789537914040548004687880862707160028711636609) (2926454536542254195325112217914610827695165923093799358233652259931720922916998595262399298251444949602766215365297306469670052888166775440989194015444605861888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G021082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G021082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G021082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G021082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((6655166511 : Int) * 1099511627776 - (851861313407 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G021082P03LogUp - q11EdgeS003G021082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (851861313407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (851861313407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (851861313407 : Int) = (1 : Int) * 1099511627776 * (851861313407 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G021082P03LogUp - q11EdgeS003G021082P03LogDown) / q11EdgeS003G021082P03LogDown) = N3.frac (1) (851861313407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (601455905332772811130682134755700754798692611895399837554272764035097695127114251318586699790196300298557784787232966753568853503083479295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2926454536542254195325112217914610827695165923093799358233652259931720922916998595262399298251444949602766215365297306469670052888166775440989194015444605861888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1126684996568767865200168203897125168662638880391112752919956120073712555323044459176023729826806305597064992915639462990822970361944208544780839695946173256826880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-153490133356577909306163267012316643348969170993701342280631650317245210083679800727694542134669641810716638361642233881060830410275284504 : Int) * 2926454536542254195325112217914610827695165923093799358233652259931720922916998595262399298251444949602766215365297306469670052888166775440989194015444605861888 - (13179698851626539124385050650897325389352375575240183897896872685893958402001077494354052934673589354529789537914040548004687880862707160028711636609 : Int) * 601455905332772811130682134755700754798692611895399837554272764035097695127114251318586699790196300298557784787232966753568853503083479295) * (1126684996568767865200168203897125168662638880391112752919956120073712555323044459176023729826806305597064992915639462990822970361944208544780839695946173256826880 : Int) = (-287527362927073287154664940415221517697725367765556254625742648037321464688131875355309494278360070803080279056553736477878720163732699897498565708547308000645121 : Int) * 601455905332772811130682134755700754798692611895399837554272764035097695127114251318586699790196300298557784787232966753568853503083479295 * 2926454536542254195325112217914610827695165923093799358233652259931720922916998595262399298251444949602766215365297306469670052888166775440989194015444605861888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P03LogY) * q11EdgeS003G021082P03LogP6) / ((1 : Rat) - (q11EdgeS003G021082P03LogY ^ 2))))) = N3.frac (-287527362927073287154664940415221517697725367765556254625742648037321464688131875355309494278360070803080279056553736477878720163732699897498565708547308000645121) (1126684996568767865200168203897125168662638880391112752919956120073712555323044459176023729826806305597064992915639462990822970361944208544780839695946173256826880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G021082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1126684996568767865200168203897125168662638880391112752919956120073712555323044459176023729826806305597064992915639462990822970361944208544780839695946173256826880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (107449054390789782066361256017410771242393386878119731227870571143504386455826230924227116568260794219690799037517496394235894237703724722364505738825433088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-287527362927073287154664940415221517697725367765556254625742648037321464688131875355309494278360070803080279056553736477878720163732699897498565708547308000645121 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1126684996568767865200168203897125168662638880391112752919956120073712555323044459176023729826806305597064992915639462990822970361944208544780839695946173256826880) * (107449054390789782066361256017410771242393386878119731227870571143504386455826230924227116568260794219690799037517496394235894237703724722364505738825433088000000000000000000000 : Int) = (121535272080859462219233429231128939340265412373019907837671110295271686057555026980039803483413443755128697432783855402959938008604230097234216734753031922996151600850947938767 : Int) * 1126684996568767865200168203897125168662638880391112752919956120073712555323044459176023729826806305597064992915639462990822970361944208544780839695946173256826880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P03LogY) * q11EdgeS003G021082P03LogP6) / ((1 : Rat) - (q11EdgeS003G021082P03LogY ^ 2))))) + ((q11EdgeS003G021082P03LogK : Rat) * L2.lo)) = N3.frac (121535272080859462219233429231128939340265412373019907837671110295271686057555026980039803483413443755128697432783855402959938008604230097234216734753031922996151600850947938767) (107449054390789782066361256017410771242393386878119731227870571143504386455826230924227116568260794219690799037517496394235894237703724722364505738825433088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (601455905332772811130682134755700754798692611895399837554272764035097695127114251318586699790196300298557784787232966753568853503083479295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2926454536542254195325112217914610827695165923093799358233652259931720922916998595262399298251444949602766215365297306469670052888166775440989194015444605861888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (375561665522922621733389401299041722887546293463704250973318706691237518441014819725341243275602101865688330971879820996940990120648069514926946565315391085608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-153490133356577909306163267012316643348969170993701342280631650317245210083679800727694542134669641810716638361642233881060830410275284504 : Int) * 2926454536542254195325112217914610827695165923093799358233652259931720922916998595262399298251444949602766215365297306469670052888166775440989194015444605861888 + (13179698851626539124385050650897325389352375575240183897896872685893958402001077494354052934673589354529789537914040548004687880862707160028711636609 : Int) * 601455905332772811130682134755700754798692611895399837554272764035097695127114251318586699790196300298557784787232966753568853503083479295) * (375561665522922621733389401299041722887546293463704250973318706691237518441014819725341243275602101865688330971879820996940990120648069514926946565315391085608960 : Int) = (-95842454305641639679637501763148342898844809071918308477602568811980290906664509128589554869235816681127205084521932844561636313923030076411427065108400013485397 : Int) * 601455905332772811130682134755700754798692611895399837554272764035097695127114251318586699790196300298557784787232966753568853503083479295 * 2926454536542254195325112217914610827695165923093799358233652259931720922916998595262399298251444949602766215365297306469670052888166775440989194015444605861888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P03LogY) * q11EdgeS003G021082P03LogP6) / ((1 : Rat) - (q11EdgeS003G021082P03LogY ^ 2))))) = N3.frac (-95842454305641639679637501763148342898844809071918308477602568811980290906664509128589554869235816681127205084521932844561636313923030076411427065108400013485397) (375561665522922621733389401299041722887546293463704250973318706691237518441014819725341243275602101865688330971879820996940990120648069514926946565315391085608960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (375561665522922621733389401299041722887546293463704250973318706691237518441014819725341243275602101865688330971879820996940990120648069514926946565315391085608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (851861313407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (375561665522922621733389401299041722887546293463704250973318706691237518441014819725341243275602101865688330971879820996940990120648069514926946565315391085608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-95842454305641639679637501763148342898844809071918308477602568811980290906664509128589554869235816681127205084521932844561636313923030076411427065108400013485397 : Int) * 851861313407 + (1 : Int) * 375561665522922621733389401299041722887546293463704250973318706691237518441014819725341243275602101865688330971879820996940990120648069514926946565315391085608960) * (375561665522922621733389401299041722887546293463704250973318706691237518441014819725341243275602101865688330971879820996940990120648069514926946565315391085608960 : Int) = (-95842454305200767838632218568131081748816486991248800239668051414623181292312420450746622086768598803360470036636706054737231507857599289496447467671827318220117 : Int) * 375561665522922621733389401299041722887546293463704250973318706691237518441014819725341243275602101865688330971879820996940990120648069514926946565315391085608960 * 851861313407 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P03LogY) * q11EdgeS003G021082P03LogP6) / ((1 : Rat) - (q11EdgeS003G021082P03LogY ^ 2))))) + ((q11EdgeS003G021082P03LogUp - q11EdgeS003G021082P03LogDown) / q11EdgeS003G021082P03LogDown)) = N3.frac (-95842454305200767838632218568131081748816486991248800239668051414623181292312420450746622086768598803360470036636706054737231507857599289496447467671827318220117) (375561665522922621733389401299041722887546293463704250973318706691237518441014819725341243275602101865688330971879820996940990120648069514926946565315391085608960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G021082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (375561665522922621733389401299041722887546293463704250973318706691237518441014819725341243275602101865688330971879820996940990120648069514926946565315391085608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (35816351463596594022120418672470257080797795626039910409290190381168128818608743641409038856086931406563599679172498798078631412567908240788168579608477696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-95842454305200767838632218568131081748816486991248800239668051414623181292312420450746622086768598803360470036636706054737231507857599289496447467671827318220117 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 375561665522922621733389401299041722887546293463704250973318706691237518441014819725341243275602101865688330971879820996940990120648069514926946565315391085608960) * (35816351463596594022120418672470257080797795626039910409290190381168128818608743641409038856086931406563599679172498798078631412567908240788168579608477696000000000000000000000 : Int) = (40511757360651140155823096516881573841039584275694571592076682823307742472073323756835912796749678144490852572094118453820621337861794558822807620838790463763887351021154028731 : Int) * 375561665522922621733389401299041722887546293463704250973318706691237518441014819725341243275602101865688330971879820996940990120648069514926946565315391085608960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P03LogY) * q11EdgeS003G021082P03LogP6) / ((1 : Rat) - (q11EdgeS003G021082P03LogY ^ 2))))) + ((q11EdgeS003G021082P03LogUp - q11EdgeS003G021082P03LogDown) / q11EdgeS003G021082P03LogDown)) + ((q11EdgeS003G021082P03LogK : Rat) * L2.hi)) = N3.frac (40511757360651140155823096516881573841039584275694571592076682823307742472073323756835912796749678144490852572094118453820621337861794558822807620838790463763887351021154028731) (35816351463596594022120418672470257080797795626039910409290190381168128818608743641409038856086931406563599679172498798078631412567908240788168579608477696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (107449054390789782066361256017410771242393386878119731227870571143504386455826230924227116568260794219690799037517496394235894237703724722364505738825433088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1243653986491 : Int) * 107449054390789782066361256017410771242393386878119731227870571143504386455826230924227116568260794219690799037517496394235894237703724722364505738825433088000000000000000000000 ≤ (121535272080859462219233429231128939340265412373019907837671110295271686057555026980039803483413443755128697432783855402959938008604230097234216734753031922996151600850947938767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30834136982045592230312464670190647102156887504564726083144877573012975432964916119378506143104190288988938428305825791996119241354651861588623174013719427293994906336144392192 rfl
  have hInt115 : (121535272080859462219233429231128939340265412373019907837671110295271686057555026980039803483413443755128697432783855402959938008604230097234216734753031922996151600850947938767 : Int) * 1099511627776 < ((1243653986491 : Int)+1) * 107449054390789782066361256017410771242393386878119731227870571143504386455826230924227116568260794219690799037517496394235894237703724722364505738825433088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76614917408744189836048791347220124140236499373555005144725693570491411022861314804848610425156603930701860609211670602239774996349072860775882564811713660706005093663855607807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P03LogY) * q11EdgeS003G021082P03LogP6) / ((1 : Rat) - (q11EdgeS003G021082P03LogY ^ 2))))) + ((q11EdgeS003G021082P03LogK : Rat) * L2.lo))) = N3.frac (1243653986491) 1099511627776 := root129_rdn_cert (1243653986491 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (35816351463596594022120418672470257080797795626039910409290190381168128818608743641409038856086931406563599679172498798078631412567908240788168579608477696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1243653986503 : Int)-1) * 35816351463596594022120418672470257080797795626039910409290190381168128818608743641409038856086931406563599679172498798078631412567908240788168579608477696000000000000000000000 < (40511757360651140155823096516881573841039584275694571592076682823307742472073323756835912796749678144490852572094118453820621337861794558822807620838790463763887351021154028731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17238117640050083262301258823202334120878984342529671567277005282514754473210948700297146616181768679114223480778159207778046244221416997254088310065665654765761940042081632255 rfl
  have hInt119 : (40511757360651140155823096516881573841039584275694571592076682823307742472073323756835912796749678144490852572094118453820621337861794558822807620838790463763887351021154028731 : Int) * 1099511627776 ≤ (1243653986503 : Int) * 35816351463596594022120418672470257080797795626039910409290190381168128818608743641409038856086931406563599679172498798078631412567908240788168579608477696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18578233823546510759819159849267922959918811283510238842013185098653374345397794941111892239905162727449376198394339590300585168346491243534080269542812041234238059957918367744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P03LogY) * q11EdgeS003G021082P03LogP6) / ((1 : Rat) - (q11EdgeS003G021082P03LogY ^ 2))))) + ((q11EdgeS003G021082P03LogUp - q11EdgeS003G021082P03LogDown) / q11EdgeS003G021082P03LogDown)) + ((q11EdgeS003G021082P03LogK : Rat) * L2.hi))) = N3.frac (1243653986503) 1099511627776 := root129_rup_cert (1243653986503 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G021082P03LogPositive.lo = N3.frac (1243653986491) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G021082P03LogPositive.hi = N3.frac (1243653986503) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1243653986491 : Int) * 1099511627776 = (1243653986491 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P03LogY) * q11EdgeS003G021082P03LogP6) / ((1 : Rat) - (q11EdgeS003G021082P03LogY ^ 2))))) + ((q11EdgeS003G021082P03LogK : Rat) * L2.lo))) = q11EdgeS003G021082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1243653986503 : Int) * 1099511627776 = (1243653986503 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G021082P03LogY * q11EdgeS003G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P03LogY) * q11EdgeS003G021082P03LogP6) / ((1 : Rat) - (q11EdgeS003G021082P03LogY ^ 2))))) + ((q11EdgeS003G021082P03LogUp - q11EdgeS003G021082P03LogDown) / q11EdgeS003G021082P03LogDown)) + ((q11EdgeS003G021082P03LogK : Rat) * L2.hi))) = q11EdgeS003G021082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G021082P03LogValue : QI := ⟨((1243653986491 : Rat) / 1099511627776), ((1243653986503 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G021082P03LogValue_exact : logI q11EdgeS003G021082P03LogArgument = q11EdgeS003G021082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G021082P03LogArgument q11EdgeS003G021082P03LogK q11EdgeS003G021082P03LogPositive q11EdgeS003G021082P03LogValue q11EdgeS003G021082P03LogK_exact q11EdgeS003G021082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P03LogArgument = N3.frac (5035350000287361203697281339127419730855601) (1624802590544031344229763318723134751562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1624802590544031344229763318723134751562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1624802590544031344229763318723134751562499 rfl
  have hInt7 : (0 : Int) * 1624802590544031344229763318723134751562500 < (5035350000287361203697281339127419730855601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5035350000287361203697281339127419730855600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G021082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082P03LogPositive.lo = N3.frac (1243653986491) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G021082P03LogPositive.hi = N3.frac (1243653986503) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G021082P03LogValue.lo = N3.frac (1243653986491) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G021082P03LogValue.hi = N3.frac (1243653986503) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1243653986491 : Int) * 1099511627776 = (1243653986491 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G021082P03LogPositive.lo = q11EdgeS003G021082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1243653986503 : Int) * 1099511627776 = (1243653986503 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G021082P03LogPositive.hi = q11EdgeS003G021082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G021082P03AtanMagnitude : Rat := ((2207620044103164992199 : Rat) / 402198633962500000000)
def q11EdgeS003G021082P03AtanReduced : Rat := ((402198633962500000000 : Rat) / 2207620044103164992199)
def q11EdgeS003G021082P03AtanRatio : Rat := ((-598825508253164992199 : Rat) / 9232678810375159968796)
def q11EdgeS003G021082P03AtanDown : Rat := ((-71313604953 : Rat) / 1099511627776)
def q11EdgeS003G021082P03AtanUp : Rat := ((-8914200619 : Rat) / 137438953472)
def q11EdgeS003G021082P03AtanIndex : Nat := 1
theorem q11EdgeS003G021082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G021082P03AtanArgument = q11EdgeS003G021082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G021082P03AtanArgument = N3.frac (2207620044103164992199) (402198633962500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (402198633962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402198633962499999999 rfl
  have hInt5 : (0 : Int) * 402198633962500000000 ≤ (2207620044103164992199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2207620044103164992199 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G021082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G021082P03AtanMagnitude = N3.frac (2207620044103164992199) (402198633962500000000) := rfl
  have hInt8 : (402198633962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (402198633962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2207620044103164992199 : Int) * 402198633962500000000 = (2207620044103164992199 : Int) * 402198633962500000000 := rfl
  have hBridge11 : q11EdgeS003G021082P03AtanArgument = q11EdgeS003G021082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G021082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G021082P03AtanMagnitude = q11EdgeS003G021082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G021082P03AtanMagnitude = N3.frac (2207620044103164992199) (402198633962500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (402198633962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402198633962499999999 rfl
  have hInt5 : (1 : Int) * 402198633962500000000 < (2207620044103164992199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1805421410140664992198 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G021082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (402198633962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2207620044103164992199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2207620044103164992199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 402198633962500000000 * (2207620044103164992199 : Int) = (402198633962500000000 : Int) * 1 * (2207620044103164992199 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G021082P03AtanMagnitude) = N3.frac (402198633962500000000) (2207620044103164992199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G021082P03AtanReduced = N3.frac (402198633962500000000) (2207620044103164992199) := rfl
  have hInt14 : (2207620044103164992199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2207620044103164992199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (402198633962500000000 : Int) * 2207620044103164992199 = (402198633962500000000 : Int) * 2207620044103164992199 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G021082P03AtanMagnitude) = q11EdgeS003G021082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G021082P03AtanIndex_exact : atIdx q11EdgeS003G021082P03AtanReduced = q11EdgeS003G021082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G021082P03AtanReduced = N3.frac (402198633962500000000) (2207620044103164992199) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2207620044103164992199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2207620044103164992198 rfl
  have hInt12 : (1 : Int) * 2207620044103164992199 ≤ (402198633962500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1009969027596835007801 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G021082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2207620044103164992199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2207620044103164992198 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (402198633962500000000 : Int) * 8 < (3 : Int) * 2207620044103164992199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3405271060609494976596 rfl
  have hBridge25 : q11EdgeS003G021082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G021082P03AtanIndex]
theorem q11EdgeS003G021082P03AtanRatio_exact : (q11EdgeS003G021082P03AtanReduced - (q11EdgeS003G021082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G021082P03AtanReduced * ((q11EdgeS003G021082P03AtanIndex : Rat) / 4)) = q11EdgeS003G021082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G021082P03AtanReduced = N3.frac (402198633962500000000) (2207620044103164992199) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G021082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G021082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G021082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G021082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2207620044103164992199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8830480176412659968796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((402198633962500000000 : Int) * 4 - (1 : Int) * 2207620044103164992199) * (8830480176412659968796 : Int) = (-598825508253164992199 : Int) * 2207620044103164992199 * 4 := rfl
  have hBridge16 : (q11EdgeS003G021082P03AtanReduced - ((q11EdgeS003G021082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-598825508253164992199) (8830480176412659968796) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2207620044103164992199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2207620044103164992199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (402198633962500000000 : Int) * (1 : Int) * (2207620044103164992199 : Int) = (100549658490625000000 : Int) * 2207620044103164992199 * 4 := rfl
  have hBridge22 : (q11EdgeS003G021082P03AtanReduced * ((q11EdgeS003G021082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (100549658490625000000) (2207620044103164992199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2207620044103164992199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2207620044103164992199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2207620044103164992199 + (100549658490625000000 : Int) * 1) * (2207620044103164992199 : Int) = (2308169702593789992199 : Int) * 1 * 2207620044103164992199 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G021082P03AtanReduced * ((q11EdgeS003G021082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2308169702593789992199) (2207620044103164992199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8830480176412659968796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2207620044103164992199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9232678810375159968796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2308169702593789992199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-598825508253164992199 : Int) * 2207620044103164992199 * (9232678810375159968796 : Int) = (-598825508253164992199 : Int) * 8830480176412659968796 * (2308169702593789992199 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082P03AtanReduced - ((q11EdgeS003G021082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082P03AtanReduced * ((q11EdgeS003G021082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-598825508253164992199) (9232678810375159968796) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G021082P03AtanRatio = N3.frac (-598825508253164992199) (9232678810375159968796) := rfl
  have hInt35 : (9232678810375159968796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9232678810375159968796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-598825508253164992199 : Int) * 9232678810375159968796 = (-598825508253164992199 : Int) * 9232678810375159968796 := rfl
  have hBridge38 : ((q11EdgeS003G021082P03AtanReduced - ((q11EdgeS003G021082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082P03AtanReduced * ((q11EdgeS003G021082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G021082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G021082P03AtanDown_exact : rdn q11EdgeS003G021082P03AtanRatio = q11EdgeS003G021082P03AtanDown := by
  have hBridge1 : q11EdgeS003G021082P03AtanRatio = N3.frac (-598825508253164992199) (9232678810375159968796) := rfl
  have hInt2 : 0 < (9232678810375159968796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-71313604953 : Int) * 9232678810375159968796 ≤ (-598825508253164992199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7800192862276919327164 rfl
  have hInt4 : (-598825508253164992199 : Int) * 1099511627776 < ((-71313604953 : Int)+1) * 9232678810375159968796 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1432485948098240641631 rfl
  have hBridge5 : (rdn q11EdgeS003G021082P03AtanRatio) = N3.frac (-71313604953) 1099511627776 := root129_rdn_cert (-71313604953 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082P03AtanDown = N3.frac (-71313604953) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-71313604953 : Int) * 1099511627776 = (-71313604953 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G021082P03AtanRatio) = q11EdgeS003G021082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G021082P03AtanUp_exact : rup q11EdgeS003G021082P03AtanRatio = q11EdgeS003G021082P03AtanUp := by
  have hBridge1 : q11EdgeS003G021082P03AtanRatio = N3.frac (-598825508253164992199) (9232678810375159968796) := rfl
  have hInt2 : 0 < (9232678810375159968796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-71313604952 : Int)-1) * 9232678810375159968796 < (-598825508253164992199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7800192862276919327163 rfl
  have hInt4 : (-598825508253164992199 : Int) * 1099511627776 ≤ (-71313604952 : Int) * 9232678810375159968796 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1432485948098240641632 rfl
  have hBridge5 : (rup q11EdgeS003G021082P03AtanRatio) = N3.frac (-71313604952) 1099511627776 := root129_rup_cert (-71313604952 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082P03AtanUp = N3.frac (-8914200619) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-71313604952 : Int) * 137438953472 = (-8914200619 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G021082P03AtanRatio) = q11EdgeS003G021082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G021082P03AtanH0 : Rat := ((992775646697302546725987417413946466290291055021328757651693583963126928290513046017607916989042757849203571993968033525197 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G021082P03AtanH1 : Rat := ((820285567817183598798538103379572379386466710872638250817895900254079696653925047435049519655239721 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G021082P03AtanH2 : Rat := ((135639760794651364383678001653377391766291782138847863184386764625170510957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G021082P03AtanH3 : Rat := ((16024098219592645935938877688529307369662151693351 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G021082P03AtanH4 : Rat := ((13252413343498388006578055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G021082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082P03AtanP1 : Rat := ((5085630251392546132209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G021082P03AtanP2 : Rat := ((25863635053879011970904364174830245707219681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G021082P03AtanP3 : Rat := ((131532884840983788078487683746858268559067295617688142603632805329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G021082P03AtanP4 : Rat := ((668927618200239202455150120810627101166347225316247007260305993222573696263367193741761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G021082P03AtanP5 : Rat := ((3401918531111099612694307497743213904688683580544862177921820600197026425087209335750723171330077630910480049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G021082P03AtanP6 : Rat := ((17300899794591502793670338614251071189359407569148437264459686126107156817860818777574443865509361154217046422207981105358410798241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G021082P03AtanH6_exact : hsum (-q11EdgeS003G021082P03AtanDown ^ 2) 6 0 = q11EdgeS003G021082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G021082P03AtanDown = N3.frac (-71313604953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71313604953 : Int) * (-71313604953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5085630251392546132209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P03AtanDown ^ 2) = (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) := pow_two q11EdgeS003G021082P03AtanDown
  have hBridge8 : (q11EdgeS003G021082P03AtanDown ^ 2) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P03AtanDown ^ 2)) = N3.frac (-5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G021082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G021082P03AtanH5_exact : hsum (-q11EdgeS003G021082P03AtanDown ^ 2) 5 1 = q11EdgeS003G021082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G021082P03AtanDown = N3.frac (-71313604953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71313604953 : Int) * (-71313604953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5085630251392546132209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P03AtanDown ^ 2) = (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) := pow_two q11EdgeS003G021082P03AtanDown
  have hBridge8 : (q11EdgeS003G021082P03AtanDown ^ 2) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P03AtanDown ^ 2)) = N3.frac (-5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5085630251392546132209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P03AtanDown ^ 2)) * q11EdgeS003G021082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082P03AtanDown ^ 2)) * q11EdgeS003G021082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082P03AtanDown ^ 2)) * q11EdgeS003G021082P03AtanH6)) = q11EdgeS003G021082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P03AtanDown ^ 2) 5 0 q11EdgeS003G021082P03AtanH6 q11EdgeS003G021082P03AtanH5 q11EdgeS003G021082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_73a1fe8f5025e691 : q11EdgeS003G021082P03AtanH4 = N3.frac (13252413343498388006578055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G021082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P03AtanH4_exact : hsum (-q11EdgeS003G021082P03AtanDown ^ 2) 4 2 = q11EdgeS003G021082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G021082P03AtanDown = N3.frac (-71313604953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71313604953 : Int) * (-71313604953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5085630251392546132209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P03AtanDown ^ 2) = (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) := pow_two q11EdgeS003G021082P03AtanDown
  have hBridge8 : (q11EdgeS003G021082P03AtanDown ^ 2) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P03AtanDown ^ 2)) = N3.frac (-5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P03AtanH4 = N3.frac (13252413343498388006578055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_73a1fe8f5025e691
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5085630251392546132209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5085630251392546132209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P03AtanDown ^ 2)) * q11EdgeS003G021082P03AtanH5) = N3.frac (-5085630251392546132209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5085630251392546132209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13252413343498388006578055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082P03AtanDown ^ 2)) * q11EdgeS003G021082P03AtanH5)) = N3.frac (13252413343498388006578055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13252413343498388006578055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13252413343498388006578055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082P03AtanDown ^ 2)) * q11EdgeS003G021082P03AtanH5)) = q11EdgeS003G021082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P03AtanDown ^ 2) 4 1 q11EdgeS003G021082P03AtanH5 q11EdgeS003G021082P03AtanH4 q11EdgeS003G021082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_64a9f566b5a7270f : q11EdgeS003G021082P03AtanH3 = N3.frac (16024098219592645935938877688529307369662151693351) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G021082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P03AtanH3_exact : hsum (-q11EdgeS003G021082P03AtanDown ^ 2) 3 3 = q11EdgeS003G021082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G021082P03AtanDown = N3.frac (-71313604953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71313604953 : Int) * (-71313604953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5085630251392546132209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P03AtanDown ^ 2) = (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) := pow_two q11EdgeS003G021082P03AtanDown
  have hBridge8 : (q11EdgeS003G021082P03AtanDown ^ 2) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P03AtanDown ^ 2)) = N3.frac (-5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P03AtanH3 = N3.frac (16024098219592645935938877688529307369662151693351) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_64a9f566b5a7270f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P03AtanH4 = N3.frac (13252413343498388006578055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_73a1fe8f5025e691
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5085630251392546132209 : Int) * (13252413343498388006578055 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7488541578183737757379353049972263793300897055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P03AtanDown ^ 2)) * q11EdgeS003G021082P03AtanH4) = N3.frac (-7488541578183737757379353049972263793300897055) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7488541578183737757379353049972263793300897055 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16024098219592645935938877688529307369662151693351 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082P03AtanDown ^ 2)) * q11EdgeS003G021082P03AtanH4)) = N3.frac (16024098219592645935938877688529307369662151693351) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16024098219592645935938877688529307369662151693351 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16024098219592645935938877688529307369662151693351 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082P03AtanDown ^ 2)) * q11EdgeS003G021082P03AtanH4)) = q11EdgeS003G021082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P03AtanDown ^ 2) 3 2 q11EdgeS003G021082P03AtanH4 q11EdgeS003G021082P03AtanH3 q11EdgeS003G021082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_005ecbabddec189f : q11EdgeS003G021082P03AtanH2 = N3.frac (135639760794651364383678001653377391766291782138847863184386764625170510957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G021082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P03AtanH2_exact : hsum (-q11EdgeS003G021082P03AtanDown ^ 2) 2 4 = q11EdgeS003G021082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G021082P03AtanDown = N3.frac (-71313604953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71313604953 : Int) * (-71313604953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5085630251392546132209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P03AtanDown ^ 2) = (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) := pow_two q11EdgeS003G021082P03AtanDown
  have hBridge8 : (q11EdgeS003G021082P03AtanDown ^ 2) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P03AtanDown ^ 2)) = N3.frac (-5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P03AtanH2 = N3.frac (135639760794651364383678001653377391766291782138847863184386764625170510957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_005ecbabddec189f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P03AtanH3 = N3.frac (16024098219592645935938877688529307369662151693351) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_64a9f566b5a7270f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5085630251392546132209 : Int) * (16024098219592645935938877688529307369662151693351 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-81492638656845798847181180765466790484895584114959318195382574872242359 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P03AtanDown ^ 2)) * q11EdgeS003G021082P03AtanH3) = N3.frac (-81492638656845798847181180765466790484895584114959318195382574872242359) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-81492638656845798847181180765466790484895584114959318195382574872242359 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135639760794651364383678001653377391766291782138847863184386764625170510957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082P03AtanDown ^ 2)) * q11EdgeS003G021082P03AtanH3)) = N3.frac (135639760794651364383678001653377391766291782138847863184386764625170510957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135639760794651364383678001653377391766291782138847863184386764625170510957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135639760794651364383678001653377391766291782138847863184386764625170510957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082P03AtanDown ^ 2)) * q11EdgeS003G021082P03AtanH3)) = q11EdgeS003G021082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P03AtanDown ^ 2) 2 3 q11EdgeS003G021082P03AtanH3 q11EdgeS003G021082P03AtanH2 q11EdgeS003G021082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b1fc44d2b9d21fd7 : q11EdgeS003G021082P03AtanH1 = N3.frac (820285567817183598798538103379572379386466710872638250817895900254079696653925047435049519655239721) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G021082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P03AtanH1_exact : hsum (-q11EdgeS003G021082P03AtanDown ^ 2) 1 5 = q11EdgeS003G021082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G021082P03AtanDown = N3.frac (-71313604953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71313604953 : Int) * (-71313604953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5085630251392546132209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P03AtanDown ^ 2) = (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) := pow_two q11EdgeS003G021082P03AtanDown
  have hBridge8 : (q11EdgeS003G021082P03AtanDown ^ 2) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P03AtanDown ^ 2)) = N3.frac (-5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P03AtanH1 = N3.frac (820285567817183598798538103379572379386466710872638250817895900254079696653925047435049519655239721) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b1fc44d2b9d21fd7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P03AtanH2 = N3.frac (135639760794651364383678001653377391766291782138847863184386764625170510957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_005ecbabddec189f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5085630251392546132209 : Int) * (135639760794651364383678001653377391766291782138847863184386764625170510957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-689813670788927641181751165235061578524843411557688537238372919158299257207188107930294605114013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P03AtanDown ^ 2)) * q11EdgeS003G021082P03AtanH2) = N3.frac (-689813670788927641181751165235061578524843411557688537238372919158299257207188107930294605114013) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-689813670788927641181751165235061578524843411557688537238372919158299257207188107930294605114013 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820285567817183598798538103379572379386466710872638250817895900254079696653925047435049519655239721 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082P03AtanDown ^ 2)) * q11EdgeS003G021082P03AtanH2)) = N3.frac (820285567817183598798538103379572379386466710872638250817895900254079696653925047435049519655239721) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820285567817183598798538103379572379386466710872638250817895900254079696653925047435049519655239721 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820285567817183598798538103379572379386466710872638250817895900254079696653925047435049519655239721 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082P03AtanDown ^ 2)) * q11EdgeS003G021082P03AtanH2)) = q11EdgeS003G021082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P03AtanDown ^ 2) 1 4 q11EdgeS003G021082P03AtanH2 q11EdgeS003G021082P03AtanH1 q11EdgeS003G021082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8aa25e4b090e7f2c : q11EdgeS003G021082P03AtanH0 = N3.frac (992775646697302546725987417413946466290291055021328757651693583963126928290513046017607916989042757849203571993968033525197) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G021082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P03AtanH0_exact : hsum (-q11EdgeS003G021082P03AtanDown ^ 2) 0 6 = q11EdgeS003G021082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G021082P03AtanDown = N3.frac (-71313604953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71313604953 : Int) * (-71313604953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5085630251392546132209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P03AtanDown ^ 2) = (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) := pow_two q11EdgeS003G021082P03AtanDown
  have hBridge8 : (q11EdgeS003G021082P03AtanDown ^ 2) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P03AtanDown ^ 2)) = N3.frac (-5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P03AtanH0 = N3.frac (992775646697302546725987417413946466290291055021328757651693583963126928290513046017607916989042757849203571993968033525197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8aa25e4b090e7f2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P03AtanH1 = N3.frac (820285567817183598798538103379572379386466710872638250817895900254079696653925047435049519655239721) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b1fc44d2b9d21fd7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5085630251392546132209 : Int) * (820285567817183598798538103379572379386466710872638250817895900254079696653925047435049519655239721 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1390556366157260291541463807213105326645675217922294788110268305022406185970813914805544023810307253619149215539751424563 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P03AtanDown ^ 2)) * q11EdgeS003G021082P03AtanH1) = N3.frac (-1390556366157260291541463807213105326645675217922294788110268305022406185970813914805544023810307253619149215539751424563) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1390556366157260291541463807213105326645675217922294788110268305022406185970813914805544023810307253619149215539751424563 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992775646697302546725987417413946466290291055021328757651693583963126928290513046017607916989042757849203571993968033525197 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082P03AtanDown ^ 2)) * q11EdgeS003G021082P03AtanH1)) = N3.frac (992775646697302546725987417413946466290291055021328757651693583963126928290513046017607916989042757849203571993968033525197) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992775646697302546725987417413946466290291055021328757651693583963126928290513046017607916989042757849203571993968033525197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992775646697302546725987417413946466290291055021328757651693583963126928290513046017607916989042757849203571993968033525197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082P03AtanDown ^ 2)) * q11EdgeS003G021082P03AtanH1)) = q11EdgeS003G021082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P03AtanDown ^ 2) 0 5 q11EdgeS003G021082P03AtanH1 q11EdgeS003G021082P03AtanH0 q11EdgeS003G021082P03AtanH1_exact hBridge33
theorem q11EdgeS003G021082P03AtanP0_exact : (q11EdgeS003G021082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G021082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G021082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b035606f290703bd : q11EdgeS003G021082P03AtanP1 = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G021082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P03AtanP1_exact : (q11EdgeS003G021082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G021082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G021082P03AtanP1 = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b035606f290703bd
  have hBridge2 : q11EdgeS003G021082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082P03AtanDown = N3.frac (-71313604953) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71313604953 : Int) * (-71313604953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5085630251392546132209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P03AtanDown ^ 2) = (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) := pow_two q11EdgeS003G021082P03AtanDown
  have hBridge10 : (q11EdgeS003G021082P03AtanDown ^ 2) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5085630251392546132209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5085630251392546132209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P03AtanP0 * (q11EdgeS003G021082P03AtanDown ^ 2)) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5085630251392546132209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5085630251392546132209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P03AtanP0 * (q11EdgeS003G021082P03AtanDown ^ 2)) = q11EdgeS003G021082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P03AtanDown ^ 2) 0 q11EdgeS003G021082P03AtanP0 q11EdgeS003G021082P03AtanP1 q11EdgeS003G021082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c1c7f9b91bafaf5e : q11EdgeS003G021082P03AtanP2 = N3.frac (25863635053879011970904364174830245707219681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G021082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P03AtanP2_exact : (q11EdgeS003G021082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G021082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G021082P03AtanP2 = N3.frac (25863635053879011970904364174830245707219681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c1c7f9b91bafaf5e
  have hBridge2 : q11EdgeS003G021082P03AtanP1 = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b035606f290703bd
  have hBridge3 : q11EdgeS003G021082P03AtanDown = N3.frac (-71313604953) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71313604953 : Int) * (-71313604953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5085630251392546132209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P03AtanDown ^ 2) = (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) := pow_two q11EdgeS003G021082P03AtanDown
  have hBridge10 : (q11EdgeS003G021082P03AtanDown ^ 2) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5085630251392546132209 : Int) * (5085630251392546132209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (25863635053879011970904364174830245707219681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P03AtanP1 * (q11EdgeS003G021082P03AtanDown ^ 2)) = N3.frac (25863635053879011970904364174830245707219681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25863635053879011970904364174830245707219681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (25863635053879011970904364174830245707219681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P03AtanP1 * (q11EdgeS003G021082P03AtanDown ^ 2)) = q11EdgeS003G021082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P03AtanDown ^ 2) 1 q11EdgeS003G021082P03AtanP1 q11EdgeS003G021082P03AtanP2 q11EdgeS003G021082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_139bfb211d042218 : q11EdgeS003G021082P03AtanP3 = N3.frac (131532884840983788078487683746858268559067295617688142603632805329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G021082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P03AtanP3_exact : (q11EdgeS003G021082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G021082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G021082P03AtanP3 = N3.frac (131532884840983788078487683746858268559067295617688142603632805329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_139bfb211d042218
  have hBridge2 : q11EdgeS003G021082P03AtanP2 = N3.frac (25863635053879011970904364174830245707219681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c1c7f9b91bafaf5e
  have hBridge3 : q11EdgeS003G021082P03AtanDown = N3.frac (-71313604953) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71313604953 : Int) * (-71313604953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5085630251392546132209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P03AtanDown ^ 2) = (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) := pow_two q11EdgeS003G021082P03AtanDown
  have hBridge10 : (q11EdgeS003G021082P03AtanDown ^ 2) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25863635053879011970904364174830245707219681 : Int) * (5085630251392546132209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (131532884840983788078487683746858268559067295617688142603632805329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P03AtanP2 * (q11EdgeS003G021082P03AtanDown ^ 2)) = N3.frac (131532884840983788078487683746858268559067295617688142603632805329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131532884840983788078487683746858268559067295617688142603632805329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (131532884840983788078487683746858268559067295617688142603632805329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P03AtanP2 * (q11EdgeS003G021082P03AtanDown ^ 2)) = q11EdgeS003G021082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P03AtanDown ^ 2) 2 q11EdgeS003G021082P03AtanP2 q11EdgeS003G021082P03AtanP3 q11EdgeS003G021082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0c28381f29bb1ec0 : q11EdgeS003G021082P03AtanP4 = N3.frac (668927618200239202455150120810627101166347225316247007260305993222573696263367193741761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G021082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P03AtanP4_exact : (q11EdgeS003G021082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G021082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G021082P03AtanP4 = N3.frac (668927618200239202455150120810627101166347225316247007260305993222573696263367193741761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c28381f29bb1ec0
  have hBridge2 : q11EdgeS003G021082P03AtanP3 = N3.frac (131532884840983788078487683746858268559067295617688142603632805329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_139bfb211d042218
  have hBridge3 : q11EdgeS003G021082P03AtanDown = N3.frac (-71313604953) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71313604953 : Int) * (-71313604953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5085630251392546132209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P03AtanDown ^ 2) = (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) := pow_two q11EdgeS003G021082P03AtanDown
  have hBridge10 : (q11EdgeS003G021082P03AtanDown ^ 2) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131532884840983788078487683746858268559067295617688142603632805329 : Int) * (5085630251392546132209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (668927618200239202455150120810627101166347225316247007260305993222573696263367193741761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P03AtanP3 * (q11EdgeS003G021082P03AtanDown ^ 2)) = N3.frac (668927618200239202455150120810627101166347225316247007260305993222573696263367193741761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (668927618200239202455150120810627101166347225316247007260305993222573696263367193741761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (668927618200239202455150120810627101166347225316247007260305993222573696263367193741761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P03AtanP3 * (q11EdgeS003G021082P03AtanDown ^ 2)) = q11EdgeS003G021082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P03AtanDown ^ 2) 3 q11EdgeS003G021082P03AtanP3 q11EdgeS003G021082P03AtanP4 q11EdgeS003G021082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f51768ad887f364b : q11EdgeS003G021082P03AtanP5 = N3.frac (3401918531111099612694307497743213904688683580544862177921820600197026425087209335750723171330077630910480049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G021082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P03AtanP5_exact : (q11EdgeS003G021082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G021082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G021082P03AtanP5 = N3.frac (3401918531111099612694307497743213904688683580544862177921820600197026425087209335750723171330077630910480049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f51768ad887f364b
  have hBridge2 : q11EdgeS003G021082P03AtanP4 = N3.frac (668927618200239202455150120810627101166347225316247007260305993222573696263367193741761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c28381f29bb1ec0
  have hBridge3 : q11EdgeS003G021082P03AtanDown = N3.frac (-71313604953) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71313604953 : Int) * (-71313604953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5085630251392546132209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P03AtanDown ^ 2) = (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) := pow_two q11EdgeS003G021082P03AtanDown
  have hBridge10 : (q11EdgeS003G021082P03AtanDown ^ 2) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (668927618200239202455150120810627101166347225316247007260305993222573696263367193741761 : Int) * (5085630251392546132209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3401918531111099612694307497743213904688683580544862177921820600197026425087209335750723171330077630910480049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P03AtanP4 * (q11EdgeS003G021082P03AtanDown ^ 2)) = N3.frac (3401918531111099612694307497743213904688683580544862177921820600197026425087209335750723171330077630910480049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3401918531111099612694307497743213904688683580544862177921820600197026425087209335750723171330077630910480049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3401918531111099612694307497743213904688683580544862177921820600197026425087209335750723171330077630910480049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P03AtanP4 * (q11EdgeS003G021082P03AtanDown ^ 2)) = q11EdgeS003G021082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P03AtanDown ^ 2) 4 q11EdgeS003G021082P03AtanP4 q11EdgeS003G021082P03AtanP5 q11EdgeS003G021082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3101917824432034 : q11EdgeS003G021082P03AtanP6 = N3.frac (17300899794591502793670338614251071189359407569148437264459686126107156817860818777574443865509361154217046422207981105358410798241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G021082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P03AtanP6_exact : (q11EdgeS003G021082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G021082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G021082P03AtanP6 = N3.frac (17300899794591502793670338614251071189359407569148437264459686126107156817860818777574443865509361154217046422207981105358410798241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3101917824432034
  have hBridge2 : q11EdgeS003G021082P03AtanP5 = N3.frac (3401918531111099612694307497743213904688683580544862177921820600197026425087209335750723171330077630910480049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f51768ad887f364b
  have hBridge3 : q11EdgeS003G021082P03AtanDown = N3.frac (-71313604953) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71313604953 : Int) * (-71313604953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5085630251392546132209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P03AtanDown ^ 2) = (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanDown) := pow_two q11EdgeS003G021082P03AtanDown
  have hBridge10 : (q11EdgeS003G021082P03AtanDown ^ 2) = N3.frac (5085630251392546132209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3401918531111099612694307497743213904688683580544862177921820600197026425087209335750723171330077630910480049 : Int) * (5085630251392546132209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (17300899794591502793670338614251071189359407569148437264459686126107156817860818777574443865509361154217046422207981105358410798241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P03AtanP5 * (q11EdgeS003G021082P03AtanDown ^ 2)) = N3.frac (17300899794591502793670338614251071189359407569148437264459686126107156817860818777574443865509361154217046422207981105358410798241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17300899794591502793670338614251071189359407569148437264459686126107156817860818777574443865509361154217046422207981105358410798241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (17300899794591502793670338614251071189359407569148437264459686126107156817860818777574443865509361154217046422207981105358410798241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P03AtanP5 * (q11EdgeS003G021082P03AtanDown ^ 2)) = q11EdgeS003G021082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P03AtanDown ^ 2) 5 q11EdgeS003G021082P03AtanP5 q11EdgeS003G021082P03AtanP6 q11EdgeS003G021082P03AtanP5_exact hBridge19
def q11EdgeS003G021082P03AtanSeries : QI := ⟨((-1112670340206861413500373184717589151512991100334510640683063602824442918837551820851474520474182655918602819550254432588676562785043528724559966274896436347513 : Rat) / (5005 * 2 ^ 520)), ((-1112670340191236111988101015737821553808030728133631905585406061529734853118453423781526381236286796250205704555790022864723822349903687168441189337931262508423 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G021082P03AtanShifted : QI := ⟨((295243870326493401190611804309815391369514084384016389728076965938553283247776719420273790306645081778741442288462203594220207689254995916356951359869957609516384778596458711 : Rat) / (477313995361328125 * 2 ^ 520)), ((295243870327983546067724238818017114404224471203882675829426898129631975616581430445814312202130113689568175495780985425161799760183016703652728917901397928708501803170455337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G021082P03AtanPositive : QI := ⟨((2278242016167627223929272275389249380810156952566331386158104471500658819292829864288475237542301814253395916281758247287085890846453882786025467968611373642789822611512434903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2278242016169117368814576369893711198874575346602508739137876550411960281297316511962676334263289544237818032895122604271297576844411122651021811711148892158097894276378844969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G021082P03AtanValue : QI := ⟨((1528965794971 : Rat) / 1099511627776), ((1528965794973 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_774e1df0966d4704 : q11EdgeS003G021082P03AtanSeries.lo = N3.frac (-1112670340206861413500373184717589151512991100334510640683063602824442918837551820851474520474182655918602819550254432588676562785043528724559966274896436347513) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef80ef032b9d4808 : q11EdgeS003G021082P03AtanSeries.hi = N3.frac (-1112670340191236111988101015737821553808030728133631905585406061529734853118453423781526381236286796250205704555790022864723822349903687168441189337931262508423) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P03AtanSeries_exact : atser q11EdgeS003G021082P03AtanRatio = q11EdgeS003G021082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G021082P03AtanRatio q11EdgeS003G021082P03AtanDown q11EdgeS003G021082P03AtanUp q11EdgeS003G021082P03AtanH0 q11EdgeS003G021082P03AtanP6 q11EdgeS003G021082P03AtanSeries
    q11EdgeS003G021082P03AtanDown_exact q11EdgeS003G021082P03AtanUp_exact q11EdgeS003G021082P03AtanH0_exact q11EdgeS003G021082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P03AtanDown = N3.frac (-71313604953) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G021082P03AtanUp = N3.frac (-8914200619) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G021082P03AtanH0 = N3.frac (992775646697302546725987417413946466290291055021328757651693583963126928290513046017607916989042757849203571993968033525197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8aa25e4b090e7f2c
  have hBridge7 : q11EdgeS003G021082P03AtanP6 = N3.frac (17300899794591502793670338614251071189359407569148437264459686126107156817860818777574443865509361154217046422207981105358410798241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3101917824432034
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-71313604953 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71313604952 rfl
  have hBridge11 : q11EdgeS003G021082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-71313604953 : Int) * (992775646697302546725987417413946466290291055021328757651693583963126928290513046017607916989042757849203571993968033525197 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-70798410275530532987937890224306891169716147717180626012311152218151169882706006981392400874201812462883743478854330841726158829500741 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanH0) = N3.frac (-70798410275530532987937890224306891169716147717180626012311152218151169882706006981392400874201812462883743478854330841726158829500741) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G021082P03AtanDown) = N3.frac (71313604953) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-71313604953) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (71313604953 : Int) * (17300899794591502793670338614251071189359407569148437264459686126107156817860818777574443865509361154217046422207981105358410798241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1233789533282937276238402396850442346755056648520369685694982043391580721054947004841068265373608843475238558571802010551217979141648061287673 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G021082P03AtanDown) * q11EdgeS003G021082P03AtanP6) = N3.frac (1233789533282937276238402396850442346755056648520369685694982043391580721054947004841068265373608843475238558571802010551217979141648061287673) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1233789533282937276238402396850442346755056648520369685694982043391580721054947004841068265373608843475238558571802010551217979141648061287673 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1233789533282937276238402396850442346755056648520369685694982043391580721054947004841068265373608843475238558571802010551217979141648061287673 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G021082P03AtanDown) * q11EdgeS003G021082P03AtanP6) / (13 : Rat)) = N3.frac (1233789533282937276238402396850442346755056648520369685694982043391580721054947004841068265373608843475238558571802010551217979141648061287673) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-70798410275530532987937890224306891169716147717180626012311152218151169882706006981392400874201812462883743478854330841726158829500741 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1233789533282937276238402396850442346755056648520369685694982043391580721054947004841068265373608843475238558571802010551217979141648061287673 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1112670340206861413500373184717589151512991100334510640683063602824442918837551820851474520474182655918602819550254432588676562785043528724559966274896436347513 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanH0) - (((-q11EdgeS003G021082P03AtanDown) * q11EdgeS003G021082P03AtanP6) / (13 : Rat))) = N3.frac (-1112670340206861413500373184717589151512991100334510640683063602824442918837551820851474520474182655918602819550254432588676562785043528724559966274896436347513) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-70798410275530532987937890224306891169716147717180626012311152218151169882706006981392400874201812462883743478854330841726158829500741 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1233789533282937276238402396850442346755056648520369685694982043391580721054947004841068265373608843475238558571802010551217979141648061287673 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1112670340206860463482432556855886447943145525493903639289444242139784933701378409334319308164988928296038481871444956654986462497495404286716027205889244839303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanH0) + (((-q11EdgeS003G021082P03AtanDown) * q11EdgeS003G021082P03AtanP6) / (13 : Rat))) = N3.frac (-1112670340206860463482432556855886447943145525493903639289444242139784933701378409334319308164988928296038481871444956654986462497495404286716027205889244839303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-8914200619 : Int) * 1099511627776 - (-71313604953 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G021082P03AtanUp - q11EdgeS003G021082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1112670340206860463482432556855886447943145525493903639289444242139784933701378409334319308164988928296038481871444956654986462497495404286716027205889244839303 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1112670340191236111988101015737821553808030728133631905585406061529734853118453423781526381236286796250205704555790022864723822349903687168441189337931262508423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanH0) + (((-q11EdgeS003G021082P03AtanDown) * q11EdgeS003G021082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G021082P03AtanUp - q11EdgeS003G021082P03AtanDown)) = N3.frac (-1112670340191236111988101015737821553808030728133631905585406061529734853118453423781526381236286796250205704555790022864723822349903687168441189337931262508423) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G021082P03AtanSeries.lo = N3.frac (-1112670340206861413500373184717589151512991100334510640683063602824442918837551820851474520474182655918602819550254432588676562785043528724559966274896436347513) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_774e1df0966d4704
  have hBridge53 : q11EdgeS003G021082P03AtanSeries.hi = N3.frac (-1112670340191236111988101015737821553808030728133631905585406061529734853118453423781526381236286796250205704555790022864723822349903687168441189337931262508423) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef80ef032b9d4808
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1112670340206861413500373184717589151512991100334510640683063602824442918837551820851474520474182655918602819550254432588676562785043528724559966274896436347513 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1112670340206861413500373184717589151512991100334510640683063602824442918837551820851474520474182655918602819550254432588676562785043528724559966274896436347513 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanH0) - (((-q11EdgeS003G021082P03AtanDown) * q11EdgeS003G021082P03AtanP6) / (13 : Rat))) = q11EdgeS003G021082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1112670340191236111988101015737821553808030728133631905585406061529734853118453423781526381236286796250205704555790022864723822349903687168441189337931262508423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1112670340191236111988101015737821553808030728133631905585406061529734853118453423781526381236286796250205704555790022864723822349903687168441189337931262508423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G021082P03AtanDown * q11EdgeS003G021082P03AtanH0) + (((-q11EdgeS003G021082P03AtanDown) * q11EdgeS003G021082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G021082P03AtanUp - q11EdgeS003G021082P03AtanDown)) = q11EdgeS003G021082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8a1d5b1198d6f08e : q11EdgeS003G021082P03AtanShifted.lo = N3.frac (295243870326493401190611804309815391369514084384016389728076965938553283247776719420273790306645081778741442288462203594220207689254995916356951359869957609516384778596458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a2e2d3965e68ae1 : q11EdgeS003G021082P03AtanShifted.hi = N3.frac (295243870327983546067724238818017114404224471203882675829426898129631975616581430445814312202130113689568175495780985425161799760183016703652728917901397928708501803170455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P03AtanShifted_exact : atanS q11EdgeS003G021082P03AtanReduced = q11EdgeS003G021082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G021082P03AtanReduced q11EdgeS003G021082P03AtanRatio q11EdgeS003G021082P03AtanIndex q11EdgeS003G021082P03AtanSeries q11EdgeS003G021082P03AtanShifted
    q11EdgeS003G021082P03AtanIndex_exact q11EdgeS003G021082P03AtanRatio_exact q11EdgeS003G021082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G021082P03AtanSeries.lo = N3.frac (-1112670340206861413500373184717589151512991100334510640683063602824442918837551820851474520474182655918602819550254432588676562785043528724559966274896436347513) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_774e1df0966d4704
  have hBridge9 : q11EdgeS003G021082P03AtanSeries.hi = N3.frac (-1112670340191236111988101015737821553808030728133631905585406061529734853118453423781526381236286796250205704555790022864723822349903687168441189337931262508423) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef80ef032b9d4808
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1112670340206861413500373184717589151512991100334510640683063602824442918837551820851474520474182655918602819550254432588676562785043528724559966274896436347513 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (295243870326493401190611804309815391369514084384016389728076965938553283247776719420273790306645081778741442288462203594220207689254995916356951359869957609516384778596458711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G021082P03AtanSeries.lo) = N3.frac (295243870326493401190611804309815391369514084384016389728076965938553283247776719420273790306645081778741442288462203594220207689254995916356951359869957609516384778596458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1112670340191236111988101015737821553808030728133631905585406061529734853118453423781526381236286796250205704555790022864723822349903687168441189337931262508423 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (295243870327983546067724238818017114404224471203882675829426898129631975616581430445814312202130113689568175495780985425161799760183016703652728917901397928708501803170455337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G021082P03AtanSeries.hi) = N3.frac (295243870327983546067724238818017114404224471203882675829426898129631975616581430445814312202130113689568175495780985425161799760183016703652728917901397928708501803170455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G021082P03AtanShifted.lo = N3.frac (295243870326493401190611804309815391369514084384016389728076965938553283247776719420273790306645081778741442288462203594220207689254995916356951359869957609516384778596458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a1d5b1198d6f08e
  have hBridge21 : q11EdgeS003G021082P03AtanShifted.hi = N3.frac (295243870327983546067724238818017114404224471203882675829426898129631975616581430445814312202130113689568175495780985425161799760183016703652728917901397928708501803170455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a2e2d3965e68ae1
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (295243870326493401190611804309815391369514084384016389728076965938553283247776719420273790306645081778741442288462203594220207689254995916356951359869957609516384778596458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (295243870326493401190611804309815391369514084384016389728076965938553283247776719420273790306645081778741442288462203594220207689254995916356951359869957609516384778596458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G021082P03AtanSeries.lo) = q11EdgeS003G021082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (295243870327983546067724238818017114404224471203882675829426898129631975616581430445814312202130113689568175495780985425161799760183016703652728917901397928708501803170455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (295243870327983546067724238818017114404224471203882675829426898129631975616581430445814312202130113689568175495780985425161799760183016703652728917901397928708501803170455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G021082P03AtanSeries.hi) = q11EdgeS003G021082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G021082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c6ad4c8ca4b0347f : q11EdgeS003G021082P03AtanPositive.lo = N3.frac (2278242016167627223929272275389249380810156952566331386158104471500658819292829864288475237542301814253395916281758247287085890846453882786025467968611373642789822611512434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74bcf47edf4ee178 : q11EdgeS003G021082P03AtanPositive.hi = N3.frac (2278242016169117368814576369893711198874575346602508739137876550411960281297316511962676334263289544237818032895122604271297576844411122651021811711148892158097894276378844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P03AtanPositive_exact : atanP q11EdgeS003G021082P03AtanMagnitude = q11EdgeS003G021082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G021082P03AtanMagnitude q11EdgeS003G021082P03AtanReduced q11EdgeS003G021082P03AtanShifted q11EdgeS003G021082P03AtanPositive
    q11EdgeS003G021082P03AtanReduced_exact q11EdgeS003G021082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P03AtanMagnitude = N3.frac (2207620044103164992199) (402198633962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (402198633962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402198633962499999999 rfl
  have hInt7 : (1 : Int) * 402198633962500000000 < (2207620044103164992199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1805421410140664992198 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G021082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G021082P03AtanShifted.lo = N3.frac (295243870326493401190611804309815391369514084384016389728076965938553283247776719420273790306645081778741442288462203594220207689254995916356951359869957609516384778596458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a1d5b1198d6f08e
  have hBridge24 : q11EdgeS003G021082P03AtanShifted.hi = N3.frac (295243870327983546067724238818017114404224471203882675829426898129631975616581430445814312202130113689568175495780985425161799760183016703652728917901397928708501803170455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a2e2d3965e68ae1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (295243870327983546067724238818017114404224471203882675829426898129631975616581430445814312202130113689568175495780985425161799760183016703652728917901397928708501803170455337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2278242016167627223929272275389249380810156952566331386158104471500658819292829864288475237542301814253395916281758247287085890846453882786025467968611373642789822611512434903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082P03AtanShifted.hi) = N3.frac (2278242016167627223929272275389249380810156952566331386158104471500658819292829864288475237542301814253395916281758247287085890846453882786025467968611373642789822611512434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (295243870326493401190611804309815391369514084384016389728076965938553283247776719420273790306645081778741442288462203594220207689254995916356951359869957609516384778596458711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2278242016169117368814576369893711198874575346602508739137876550411960281297316511962676334263289544237818032895122604271297576844411122651021811711148892158097894276378844969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082P03AtanShifted.lo) = N3.frac (2278242016169117368814576369893711198874575346602508739137876550411960281297316511962676334263289544237818032895122604271297576844411122651021811711148892158097894276378844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G021082P03AtanPositive.lo = N3.frac (2278242016167627223929272275389249380810156952566331386158104471500658819292829864288475237542301814253395916281758247287085890846453882786025467968611373642789822611512434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6ad4c8ca4b0347f
  have hBridge46 : q11EdgeS003G021082P03AtanPositive.hi = N3.frac (2278242016169117368814576369893711198874575346602508739137876550411960281297316511962676334263289544237818032895122604271297576844411122651021811711148892158097894276378844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74bcf47edf4ee178
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2278242016167627223929272275389249380810156952566331386158104471500658819292829864288475237542301814253395916281758247287085890846453882786025467968611373642789822611512434903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2278242016167627223929272275389249380810156952566331386158104471500658819292829864288475237542301814253395916281758247287085890846453882786025467968611373642789822611512434903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082P03AtanShifted.hi) = q11EdgeS003G021082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2278242016169117368814576369893711198874575346602508739137876550411960281297316511962676334263289544237818032895122604271297576844411122651021811711148892158097894276378844969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2278242016169117368814576369893711198874575346602508739137876550411960281297316511962676334263289544237818032895122604271297576844411122651021811711148892158097894276378844969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082P03AtanShifted.lo) = q11EdgeS003G021082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G021082P03AtanValue_exact : atanI q11EdgeS003G021082P03AtanArgument = q11EdgeS003G021082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G021082P03AtanArgument q11EdgeS003G021082P03AtanMagnitude q11EdgeS003G021082P03AtanPositive q11EdgeS003G021082P03AtanValue
    q11EdgeS003G021082P03AtanMagnitude_exact q11EdgeS003G021082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P03AtanArgument = N3.frac (2207620044103164992199) (402198633962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (402198633962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402198633962499999999 rfl
  have hInt7 : (0 : Int) * 402198633962500000000 ≤ (2207620044103164992199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2207620044103164992199 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G021082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082P03AtanPositive.lo = N3.frac (2278242016167627223929272275389249380810156952566331386158104471500658819292829864288475237542301814253395916281758247287085890846453882786025467968611373642789822611512434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6ad4c8ca4b0347f
  have hBridge10 : q11EdgeS003G021082P03AtanPositive.hi = N3.frac (2278242016169117368814576369893711198874575346602508739137876550411960281297316511962676334263289544237818032895122604271297576844411122651021811711148892158097894276378844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74bcf47edf4ee178
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1528965794971 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2278242016167627223929272275389249380810156952566331386158104471500658819292829864288475237542301814253395916281758247287085890846453882786025467968611373642789822611512434903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1352901461744395110089905147002775306689183360169419209518517772957124329215449743201633112322475762733189633583424830080344718194321973306786870370218577430328577462766665728 rfl
  have hInt13 : (2278242016167627223929272275389249380810156952566331386158104471500658819292829864288475237542301814253395916281758247287085890846453882786025467968611373642789822611512434903 : Int) * 1099511627776 < ((1528965794971 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 285430537507623895851696296259438068995245983875134717617869556774990635885089871517443568886639267920829151822418985459768518706893665916404057688264110569671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G021082P03AtanPositive.lo) = N3.frac (1528965794971) 1099511627776 := root129_rdn_cert (1528965794971 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1528965794973 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2278242016169117368814576369893711198874575346602508739137876550411960281297316511962676334263289544237818032895122604271297576844411122651021811711148892158097894276378844969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1353001090955161873506853378589591984437886023540987767622722854426739163633162504540191528808485292334707431667726218315583296099314726729454777829852539779257458715938258943 rfl
  have hInt17 : (2278242016169117368814576369893711198874575346602508739137876550411960281297316511962676334263289544237818032895122604271297576844411122651021811711148892158097894276378844969 : Int) * 1099511627776 ≤ (1528965794973 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 285330908296857132434748064672621391246543320503566159513664475305375801467377110178885152400629738319311353738117597224529940801900912493736150228630148220742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G021082P03AtanPositive.hi) = N3.frac (1528965794973) 1099511627776 := root129_rup_cert (1528965794973 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G021082P03AtanValue.lo = N3.frac (1528965794971) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G021082P03AtanValue.hi = N3.frac (1528965794973) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1528965794971 : Int) * 1099511627776 = (1528965794971 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G021082P03AtanPositive.lo) = q11EdgeS003G021082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1528965794973 : Int) * 1099511627776 = (1528965794973 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G021082P03AtanPositive.hi) = q11EdgeS003G021082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G021082P03 : EV := ⟨⟨((-86217541019 : Rat) / 274877906944), ((-344870164063 : Rat) / 1099511627776)⟩, ⟨((1243653986491 : Rat) / 2199023255552), ((1243653986503 : Rat) / 2199023255552)⟩, ⟨((1528965794971 : Rat) / 1099511627776), ((1528965794973 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G021082P03AtU_exact : edge q11EdgeS003G021082P03U q11EdgeS003G021082Y = q11EdgeS003G021082P03 := by
  refine q11Edge082_exact q11EdgeS003G021082P03U q11EdgeS003G021082Y q11EdgeS003G021082P03LogArgument q11EdgeS003G021082P03AtanArgument q11EdgeS003G021082P03LogValue q11EdgeS003G021082P03AtanValue q11EdgeS003G021082P03
    q11EdgeS003G021082P03LogArgument_exact q11EdgeS003G021082P03AtanArgument_exact q11EdgeS003G021082P03LogValue_exact q11EdgeS003G021082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P03U = N3.frac (2207620044103164992199) (1274677445687351661250) := rfl
  have hBridge5 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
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
  have hInt17 : 0 < (1274677445687351661250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1274677445687351661249 rfl
  have hInt18 : (0 : Int) * 1274677445687351661250 ≤ (2207620044103164992199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2207620044103164992199 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G021082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1019741956549881329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019741956549881328 rfl
  have hInt22 : (0 : Int) * 1019741956549881329 ≤ (321758907170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321758907170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G021082P03LogValue.lo = N3.frac (1243653986491) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G021082P03LogValue.hi = N3.frac (1243653986503) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1243653986491 : Int) * (2199023255552 : Int) = (1243653986491 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P03LogValue.lo) = N3.frac (1243653986491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1243653986503 : Int) * (2199023255552 : Int) = (1243653986503 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P03LogValue.hi) = N3.frac (1243653986503) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G021082P03AtanValue.lo = N3.frac (1528965794971) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G021082P03AtanValue.hi = N3.frac (1528965794973) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1243653986491 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-955369269061 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P03LogValue.lo) - (1 : Rat)) = N3.frac (-955369269061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1274677445687351661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2803045346394107712471050485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2207620044103164992199 : Int) * (-955369269061 : Int) * (2803045346394107712471050485760000 : Int) = (-2109092347899253321873842397055139 : Int) * 1274677445687351661250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2109092347899253321873842397055139) (2803045346394107712471050485760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (321758907170000000 : Int) * (1528965794971 : Int) * (8759516707481586601472032768 : Int) = (3843424713204525326891171875 : Int) * 1019741956549881329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G021082Y * q11EdgeS003G021082P03AtanValue.lo) = N3.frac (3843424713204525326891171875) (8759516707481586601472032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2803045346394107712471050485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2803045346394107712471050485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2109092347899253321873842397055139 : Int) * 8759516707481586601472032768 + (3843424713204525326891171875 : Int) * 2803045346394107712471050485760000) * (2803045346394107712471050485760000 : Int) = (-879196439673805217268667397055139 : Int) * 2803045346394107712471050485760000 * 8759516707481586601472032768 := rfl
  have hBridge57 : ((q11EdgeS003G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P03AtanValue.lo)) = N3.frac (-879196439673805217268667397055139) (2803045346394107712471050485760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1243653986503 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-955369269049 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P03LogValue.hi) - (1 : Rat)) = N3.frac (-955369269049) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1274677445687351661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2803045346394107712471050485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2207620044103164992199 : Int) * (-955369269049 : Int) * (2803045346394107712471050485760000 : Int) = (-2109092347872761881344604417148751 : Int) * 1274677445687351661250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2109092347872761881344604417148751) (2803045346394107712471050485760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (321758907170000000 : Int) * (1528965794973 : Int) * (8759516707481586601472032768 : Int) = (3843424713209552809815703125 : Int) * 1019741956549881329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G021082Y * q11EdgeS003G021082P03AtanValue.hi) = N3.frac (3843424713209552809815703125) (8759516707481586601472032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2803045346394107712471050485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2803045346394107712471050485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2109092347872761881344604417148751 : Int) * 8759516707481586601472032768 + (3843424713209552809815703125 : Int) * 2803045346394107712471050485760000) * (2803045346394107712471050485760000 : Int) = (-879196439645704982203579417148751 : Int) * 2803045346394107712471050485760000 * 8759516707481586601472032768 := rfl
  have hBridge77 : ((q11EdgeS003G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P03AtanValue.hi)) = N3.frac (-879196439645704982203579417148751) (2803045346394107712471050485760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2803045346394107712471050485760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-344870164076 : Int) * 2803045346394107712471050485760000 ≤ (-879196439673805217268667397055139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2794820852474377965693910841819136 rfl
  have hInt80 : (-879196439673805217268667397055139 : Int) * 1099511627776 < ((-344870164076 : Int)+1) * 2803045346394107712471050485760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8224493919729746777139643940863 rfl
  have hBridge81 : (rdn ((q11EdgeS003G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P03AtanValue.lo))) = N3.frac (-344870164076) 1099511627776 := root129_rdn_cert (-344870164076 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2803045346394107712471050485760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-344870164063 : Int)-1) * 2803045346394107712471050485760000 < (-879196439645704982203579417148751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54811893048203511565554993332223 rfl
  have hInt84 : (-879196439645704982203579417148751 : Int) * 1099511627776 ≤ (-344870164063 : Int) * 2803045346394107712471050485760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2748233453345904200905495492427776 rfl
  have hBridge85 : (rup ((q11EdgeS003G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P03AtanValue.hi))) = N3.frac (-344870164063) 1099511627776 := root129_rup_cert (-344870164063 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G021082P03.g.lo = N3.frac (-86217541019) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-344870164076 : Int) * 274877906944 = (-86217541019 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P03AtanValue.lo))) = q11EdgeS003G021082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G021082P03.g.hi = N3.frac (-344870164063) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-344870164063 : Int) * 1099511627776 = (-344870164063 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P03AtanValue.hi))) = q11EdgeS003G021082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G021082P03.l.lo = N3.frac (1243653986491) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1243653986491 : Int) * 2199023255552 = (1243653986491 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P03LogValue.lo) = q11EdgeS003G021082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G021082P03.l.hi = N3.frac (1243653986503) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1243653986503 : Int) * 2199023255552 = (1243653986503 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P03LogValue.hi) = q11EdgeS003G021082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G021082P03.a.lo = N3.frac (1528965794971) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1528965794971 : Int) * 1099511627776 = (1528965794971 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G021082P03AtanValue.lo = q11EdgeS003G021082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G021082P03.a.hi = N3.frac (1528965794973) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1528965794973 : Int) * 1099511627776 = (1528965794973 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G021082P03AtanValue.hi = q11EdgeS003G021082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G021082P03_exact : edge (q11EdgeS003G021082X - pinnedEdge 3) q11EdgeS003G021082Y = q11EdgeS003G021082P03 := by
  rw [q11EdgeS003G021082P03U_exact]
  exact q11EdgeS003G021082P03AtU_exact

end Li2Lean.P0.Q11Data
end
