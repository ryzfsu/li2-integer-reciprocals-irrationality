/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G036.Coordinates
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
def q11EdgeS000G036082F00U : Rat := ((581334858297703492701 : Rat) / 200156827609215245000)
def q11EdgeS000G036082F00LogArgument : Rat := ((338114701405108132660407112482374360275401 : Rat) / 40062755638585110169598444740410025000000)
def q11EdgeS000G036082F00AtanArgument : Rat := ((193778286099234497567 : Rat) / 4275042990000000000)
theorem q11EdgeS000G036082F00U_exact : q11EdgeS000G036082X + frequencyEdge 0 = q11EdgeS000G036082F00U := by
  have hBridge1 : q11EdgeS000G036082X = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481256444493095870201 : Int) * 2 + (1 : Int) * 200156827609215245000) * (200156827609215245000 : Int) = (581334858297703492701 : Int) * 200156827609215245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G036082X + frequencyEdge 0) = N3.frac (581334858297703492701) (200156827609215245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G036082F00U = N3.frac (581334858297703492701) (200156827609215245000) := rfl
  have hInt9 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (581334858297703492701 : Int) * 200156827609215245000 = (581334858297703492701 : Int) * 200156827609215245000 := rfl
  have hBridge12 : (q11EdgeS000G036082X + frequencyEdge 0) = q11EdgeS000G036082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G036082F00LogArgument_exact : q11EdgeS000G036082F00U ^ 2 + q11EdgeS000G036082Y ^ 2 = q11EdgeS000G036082F00LogArgument := by
  have hBridge1 : q11EdgeS000G036082F00U = N3.frac (581334858297703492701) (200156827609215245000) := rfl
  have hInt2 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (581334858297703492701 : Int) * (581334858297703492701 : Int) * (40062755638585110169598444740410025000000 : Int) = (337950217472010999399507112482374360275401 : Int) * 200156827609215245000 * 200156827609215245000 := rfl
  have hBridge6 : (q11EdgeS000G036082F00U * q11EdgeS000G036082F00U) = N3.frac (337950217472010999399507112482374360275401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F00U ^ 2) = (q11EdgeS000G036082F00U * q11EdgeS000G036082F00U) := pow_two q11EdgeS000G036082F00U
  have hBridge8 : (q11EdgeS000G036082F00U ^ 2) = N3.frac (337950217472010999399507112482374360275401) (40062755638585110169598444740410025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt10 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2565025794000000 : Int) * (2565025794000000 : Int) * (1602510225543404406783937789616401 : Int) = (6579357323885330436000000000000 : Int) * 40031365521843049 * 40031365521843049 := rfl
  have hBridge14 : (q11EdgeS000G036082Y * q11EdgeS000G036082Y) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G036082Y ^ 2) = (q11EdgeS000G036082Y * q11EdgeS000G036082Y) := pow_two q11EdgeS000G036082Y
  have hBridge16 : (q11EdgeS000G036082Y ^ 2) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := hBridge15.trans hBridge14
  have hInt17 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((337950217472010999399507112482374360275401 : Int) * 1602510225543404406783937789616401 + (6579357323885330436000000000000 : Int) * 40062755638585110169598444740410025000000) * (40062755638585110169598444740410025000000 : Int) = (338114701405108132660407112482374360275401 : Int) * 40062755638585110169598444740410025000000 * 1602510225543404406783937789616401 := rfl
  have hBridge21 : ((q11EdgeS000G036082F00U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = N3.frac (338114701405108132660407112482374360275401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G036082F00LogArgument = N3.frac (338114701405108132660407112482374360275401) (40062755638585110169598444740410025000000) := rfl
  have hInt23 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338114701405108132660407112482374360275401 : Int) * 40062755638585110169598444740410025000000 = (338114701405108132660407112482374360275401 : Int) * 40062755638585110169598444740410025000000 := rfl
  have hBridge26 : ((q11EdgeS000G036082F00U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = q11EdgeS000G036082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G036082F00AtanArgument_exact : q11EdgeS000G036082F00U / q11EdgeS000G036082Y = q11EdgeS000G036082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G036082F00U = N3.frac (581334858297703492701) (200156827609215245000) := rfl
  have hBridge2 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4275042990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2565025794000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (581334858297703492701 : Int) * 40031365521843049 * (4275042990000000000 : Int) = (193778286099234497567 : Int) * 200156827609215245000 * (2565025794000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G036082F00U / q11EdgeS000G036082Y) = N3.frac (193778286099234497567) (4275042990000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G036082F00AtanArgument = N3.frac (193778286099234497567) (4275042990000000000) := rfl
  have hInt10 : (4275042990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4275042990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (193778286099234497567 : Int) * 4275042990000000000 = (193778286099234497567 : Int) * 4275042990000000000 := rfl
  have hBridge13 : (q11EdgeS000G036082F00U / q11EdgeS000G036082Y) = q11EdgeS000G036082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G036082F00LogK : Int := 3
def q11EdgeS000G036082F00LogDown : Rat := ((579966729371 : Rat) / 549755813888)
def q11EdgeS000G036082F00LogUp : Rat := ((1159933458743 : Rat) / 1099511627776)
def q11EdgeS000G036082F00LogY : Rat := ((30210915483 : Rat) / 1129722543259)
theorem q11EdgeS000G036082F00LogK_exact : logRed q11EdgeS000G036082F00LogArgument = q11EdgeS000G036082F00LogK := by
  have hBridge1 : q11EdgeS000G036082F00LogArgument = N3.frac (338114701405108132660407112482374360275401) (40062755638585110169598444740410025000000) := rfl
  have hInt2 : (40062755638585110169598444740410025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5998015411452188732568006452318254115399 : Int) * 338114701405108132660407112482374360275401 + (50621010900038446422669760334058679734451 : Int) * 40062755638585110169598444740410025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G036082F00LogArgument.num = (338114701405108132660407112482374360275401 : Int) ∧ q11EdgeS000G036082F00LogArgument.den = (40062755638585110169598444740410025000000 : Nat) := N3.canonical hInt2 (-5998015411452188732568006452318254115399) (50621010900038446422669760334058679734451) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 338114701405108132660407112482374360275401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (338114701405108132660407112482374360275401 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 338114701405108132660407112482374360275401 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40062755638585110169598444740410025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40062755638585110169598444740410025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40062755638585110169598444740410025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (320502045108680881356787557923280200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (338114701405108132660407112482374360275401 : Int) * 1 * (320502045108680881356787557923280200000000 : Int) = (338114701405108132660407112482374360275401 : Int) * 40062755638585110169598444740410025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G036082F00LogArgument / pow2z (3 : Int)) = N3.frac (338114701405108132660407112482374360275401) (320502045108680881356787557923280200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (320502045108680881356787557923280200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320502045108680881356787557923280199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (338114701405108132660407112482374360275401 : Int) * 3 ≤ (4 : Int) * 320502045108680881356787557923280200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267664076219399127445928894245997719173797 rfl
  have hBridge42 : (q11EdgeS000G036082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (320502045108680881356787557923280200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320502045108680881356787557923280199999999 rfl
  have hInt45 : (2 : Int) * 320502045108680881356787557923280200000000 ≤ (338114701405108132660407112482374360275401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 373340013997962635267646221600562680826203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G036082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G036082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G036082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 338114701405108132660407112482374360275401 : Int) - (Nat.log2 40062755638585110169598444740410025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G036082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G036082F00LogDown_exact : rdn (q11EdgeS000G036082F00LogArgument / pow2z q11EdgeS000G036082F00LogK) = q11EdgeS000G036082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G036082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G036082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F00LogArgument = N3.frac (338114701405108132660407112482374360275401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (320502045108680881356787557923280200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (338114701405108132660407112482374360275401 : Int) * 1 * (320502045108680881356787557923280200000000 : Int) = (338114701405108132660407112482374360275401 : Int) * 40062755638585110169598444740410025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F00LogArgument / pow2z q11EdgeS000G036082F00LogK) = N3.frac (338114701405108132660407112482374360275401) (320502045108680881356787557923280200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (320502045108680881356787557923280200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1159933458742 : Int) * 320502045108680881356787557923280200000000 ≤ (338114701405108132660407112482374360275401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129919341432435872281291907807316761138176 rfl
  have hInt18 : (338114701405108132660407112482374360275401 : Int) * 1099511627776 < ((1159933458742 : Int)+1) * 320502045108680881356787557923280200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190582703676245009075495650115963438861823 rfl
  have hBridge19 : (rdn (q11EdgeS000G036082F00LogArgument / pow2z q11EdgeS000G036082F00LogK)) = N3.frac (1159933458742) 1099511627776 := root129_rdn_cert (1159933458742 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082F00LogDown = N3.frac (579966729371) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159933458742 : Int) * 549755813888 = (579966729371 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G036082F00LogArgument / pow2z q11EdgeS000G036082F00LogK)) = q11EdgeS000G036082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082F00LogUp_exact : rup (q11EdgeS000G036082F00LogArgument / pow2z q11EdgeS000G036082F00LogK) = q11EdgeS000G036082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G036082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G036082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F00LogArgument = N3.frac (338114701405108132660407112482374360275401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (320502045108680881356787557923280200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (338114701405108132660407112482374360275401 : Int) * 1 * (320502045108680881356787557923280200000000 : Int) = (338114701405108132660407112482374360275401 : Int) * 40062755638585110169598444740410025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F00LogArgument / pow2z q11EdgeS000G036082F00LogK) = N3.frac (338114701405108132660407112482374360275401) (320502045108680881356787557923280200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (320502045108680881356787557923280200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1159933458743 : Int)-1) * 320502045108680881356787557923280200000000 < (338114701405108132660407112482374360275401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129919341432435872281291907807316761138175 rfl
  have hInt18 : (338114701405108132660407112482374360275401 : Int) * 1099511627776 ≤ (1159933458743 : Int) * 320502045108680881356787557923280200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190582703676245009075495650115963438861824 rfl
  have hBridge19 : (rup (q11EdgeS000G036082F00LogArgument / pow2z q11EdgeS000G036082F00LogK)) = N3.frac (1159933458743) 1099511627776 := root129_rup_cert (1159933458743 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082F00LogUp = N3.frac (1159933458743) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159933458743 : Int) * 1099511627776 = (1159933458743 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G036082F00LogArgument / pow2z q11EdgeS000G036082F00LogK)) = q11EdgeS000G036082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082F00LogY_exact : logCoordinate q11EdgeS000G036082F00LogDown = q11EdgeS000G036082F00LogY := by
  have hBridge1 : q11EdgeS000G036082F00LogDown = N3.frac (579966729371) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((579966729371 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (30210915483 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G036082F00LogDown - (1 : Rat)) = N3.frac (30210915483) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((579966729371 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1129722543259 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G036082F00LogDown + (1 : Rat)) = N3.frac (1129722543259) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30210915483 : Int) * 549755813888 * (1129722543259 : Int) = (30210915483 : Int) * 549755813888 * (1129722543259 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G036082F00LogDown - (1 : Rat)) / (q11EdgeS000G036082F00LogDown + (1 : Rat))) = N3.frac (30210915483) (1129722543259) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G036082F00LogDown = ((q11EdgeS000G036082F00LogDown - (1 : Rat)) / (q11EdgeS000G036082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G036082F00LogDown = N3.frac (30210915483) (1129722543259) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G036082F00LogY = N3.frac (30210915483) (1129722543259) := rfl
  have hInt23 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30210915483 : Int) * 1129722543259 = (30210915483 : Int) * 1129722543259 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G036082F00LogDown = q11EdgeS000G036082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G036082F00LogH0 : Rat := ((186287707233969009300774661535549245833648275615467312732998685125567451009542919374097467345333419553690665477151983446516 : Rat) / 186243292203116411124567042434550495578641439388910841020821164089098920038129973483353990455174091127939256996262234917055)
def q11EdgeS000G036082F00LogH1 : Rat := ((145990115110270257461843474897717590199792749944587867603638384948527091390595588039816605738824247 : Rat) / 437782406879478550336904547997388847225965957409839510054357392312357109664537852248321811364168965)
def q11EdgeS000G036082F00LogH2 : Rat := ((22879438531863765108788573306486070276521625145615558735775391701866614176 : Rat) / 114338755211634449904798425589071958529138846555122051221852132597938894255)
def q11EdgeS000G036082F00LogH3 : Rat := ((17927572971873280485048854262833432197560928113095 : Rat) / 125423208194772559706426448378860036091635615139197)
def q11EdgeS000G036082F00LogH4 : Rat := ((14047217566952303111861492 : Rat) / 126351029450010729507767019)
def q11EdgeS000G036082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082F00LogP1 : Rat := ((912699414320969123289 : Rat) / 1276273024747583126341081)
def q11EdgeS000G036082F00LogP2 : Rat := ((833020220901840057578949283396909282177521 : Rat) / 1628872833698344931252291537387792676514748248561)
def q11EdgeS000G036082F00LogP3 : Rat := ((760297067734633742058905985900095662648284836785479228233386569 : Rat) / 2078886458393353634632698647074035609620706301002219113124584229053434441)
def q11EdgeS000G036082F00LogP4 : Rat := ((693922688431350407151773488302273993931859159020644023340371901613560989331357705441 : Rat) / 2653226708360476062647906351499326346824036105514178848814287226135497634330532437868617038570721)
def q11EdgeS000G036082F00LogP5 : Rat := ((633342831315325852772241514680079261230941591226047954282040705168479591916104864799402676605452475115449 : Rat) / 3386241676420298384083037135173645374157117079798378927651293892529071273420544972424618008275892565962531945386586089401)
def q11EdgeS000G036082F00LogP6 : Rat := ((578051631205882248352928259588643388361267772770567638904908568837596653388526272919364720582280137203651956141846754589591761 : Rat) / 4321768906891260852640721124673022485007740017286305723817941292891601811183791876302603719585463061182466886418321620254180284270917217484982481)
theorem q11EdgeS000G036082F00LogH6_exact : hsum (q11EdgeS000G036082F00LogY ^ 2) 6 0 = q11EdgeS000G036082F00LogH6 := by
  have hBridge1 : q11EdgeS000G036082F00LogY = N3.frac (30210915483) (1129722543259) := rfl
  have hInt2 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30210915483 : Int) * (30210915483 : Int) * (1276273024747583126341081 : Int) = (912699414320969123289 : Int) * 1129722543259 * 1129722543259 := rfl
  have hBridge6 : (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) = N3.frac (912699414320969123289) (1276273024747583126341081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F00LogY ^ 2) = (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) := pow_two q11EdgeS000G036082F00LogY
  have hBridge8 : (q11EdgeS000G036082F00LogY ^ 2) = N3.frac (912699414320969123289) (1276273024747583126341081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G036082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G036082F00LogH5_exact : hsum (q11EdgeS000G036082F00LogY ^ 2) 5 1 = q11EdgeS000G036082F00LogH5 := by
  have hBridge1 : q11EdgeS000G036082F00LogY = N3.frac (30210915483) (1129722543259) := rfl
  have hInt2 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30210915483 : Int) * (30210915483 : Int) * (1276273024747583126341081 : Int) = (912699414320969123289 : Int) * 1129722543259 * 1129722543259 := rfl
  have hBridge6 : (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) = N3.frac (912699414320969123289) (1276273024747583126341081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F00LogY ^ 2) = (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) := pow_two q11EdgeS000G036082F00LogY
  have hBridge8 : (q11EdgeS000G036082F00LogY ^ 2) = N3.frac (912699414320969123289) (1276273024747583126341081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (912699414320969123289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1276273024747583126341081 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G036082F00LogY ^ 2) * q11EdgeS000G036082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082F00LogY ^ 2) * q11EdgeS000G036082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082F00LogY ^ 2) * q11EdgeS000G036082F00LogH6)) = q11EdgeS000G036082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F00LogY ^ 2) 5 0 q11EdgeS000G036082F00LogH6 q11EdgeS000G036082F00LogH5 q11EdgeS000G036082F00LogH6_exact hBridge32
theorem q11EdgeS000G036082F00LogH4_exact : hsum (q11EdgeS000G036082F00LogY ^ 2) 4 2 = q11EdgeS000G036082F00LogH4 := by
  have hBridge1 : q11EdgeS000G036082F00LogY = N3.frac (30210915483) (1129722543259) := rfl
  have hInt2 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30210915483 : Int) * (30210915483 : Int) * (1276273024747583126341081 : Int) = (912699414320969123289 : Int) * 1129722543259 * 1129722543259 := rfl
  have hBridge6 : (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) = N3.frac (912699414320969123289) (1276273024747583126341081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F00LogY ^ 2) = (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) := pow_two q11EdgeS000G036082F00LogY
  have hBridge8 : (q11EdgeS000G036082F00LogY ^ 2) = N3.frac (912699414320969123289) (1276273024747583126341081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F00LogH4 = N3.frac (14047217566952303111861492) (126351029450010729507767019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14039003272223414389751891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (912699414320969123289 : Int) * (1 : Int) * (14039003272223414389751891 : Int) = (912699414320969123289 : Int) * 1276273024747583126341081 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G036082F00LogY ^ 2) * q11EdgeS000G036082F00LogH5) = N3.frac (912699414320969123289) (14039003272223414389751891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14039003272223414389751891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126351029450010729507767019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14039003272223414389751891 + (912699414320969123289 : Int) * 9) * (126351029450010729507767019 : Int) = (14047217566952303111861492 : Int) * 9 * 14039003272223414389751891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082F00LogY ^ 2) * q11EdgeS000G036082F00LogH5)) = N3.frac (14047217566952303111861492) (126351029450010729507767019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126351029450010729507767019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126351029450010729507767019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14047217566952303111861492 : Int) * 126351029450010729507767019 = (14047217566952303111861492 : Int) * 126351029450010729507767019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082F00LogY ^ 2) * q11EdgeS000G036082F00LogH5)) = q11EdgeS000G036082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F00LogY ^ 2) 4 1 q11EdgeS000G036082F00LogH5 q11EdgeS000G036082F00LogH4 q11EdgeS000G036082F00LogH5_exact hBridge32
theorem q11EdgeS000G036082F00LogH3_exact : hsum (q11EdgeS000G036082F00LogY ^ 2) 3 3 = q11EdgeS000G036082F00LogH3 := by
  have hBridge1 : q11EdgeS000G036082F00LogY = N3.frac (30210915483) (1129722543259) := rfl
  have hInt2 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30210915483 : Int) * (30210915483 : Int) * (1276273024747583126341081 : Int) = (912699414320969123289 : Int) * 1129722543259 * 1129722543259 := rfl
  have hBridge6 : (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) = N3.frac (912699414320969123289) (1276273024747583126341081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F00LogY ^ 2) = (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) := pow_two q11EdgeS000G036082F00LogY
  have hBridge8 : (q11EdgeS000G036082F00LogY ^ 2) = N3.frac (912699414320969123289) (1276273024747583126341081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F00LogH3 = N3.frac (17927572971873280485048854262833432197560928113095) (125423208194772559706426448378860036091635615139197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F00LogH4 = N3.frac (14047217566952303111861492) (126351029450010729507767019) := rfl
  have hInt19 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126351029450010729507767019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17917601170681794243775206911265719441662230734171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (912699414320969123289 : Int) * (14047217566952303111861492 : Int) * (17917601170681794243775206911265719441662230734171 : Int) = (1424543027355177324806764509673250842671054132 : Int) * 1276273024747583126341081 * 126351029450010729507767019 := rfl
  have hBridge23 : ((q11EdgeS000G036082F00LogY ^ 2) * q11EdgeS000G036082F00LogH4) = N3.frac (1424543027355177324806764509673250842671054132) (17917601170681794243775206911265719441662230734171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17917601170681794243775206911265719441662230734171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125423208194772559706426448378860036091635615139197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17917601170681794243775206911265719441662230734171 + (1424543027355177324806764509673250842671054132 : Int) * 7) * (125423208194772559706426448378860036091635615139197 : Int) = (17927572971873280485048854262833432197560928113095 : Int) * 7 * 17917601170681794243775206911265719441662230734171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082F00LogY ^ 2) * q11EdgeS000G036082F00LogH4)) = N3.frac (17927572971873280485048854262833432197560928113095) (125423208194772559706426448378860036091635615139197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125423208194772559706426448378860036091635615139197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125423208194772559706426448378860036091635615139197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17927572971873280485048854262833432197560928113095 : Int) * 125423208194772559706426448378860036091635615139197 = (17927572971873280485048854262833432197560928113095 : Int) * 125423208194772559706426448378860036091635615139197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082F00LogY ^ 2) * q11EdgeS000G036082F00LogH4)) = q11EdgeS000G036082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F00LogY ^ 2) 3 2 q11EdgeS000G036082F00LogH4 q11EdgeS000G036082F00LogH3 q11EdgeS000G036082F00LogH4_exact hBridge32
theorem q11EdgeS000G036082F00LogH2_exact : hsum (q11EdgeS000G036082F00LogY ^ 2) 2 4 = q11EdgeS000G036082F00LogH2 := by
  have hBridge1 : q11EdgeS000G036082F00LogY = N3.frac (30210915483) (1129722543259) := rfl
  have hInt2 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30210915483 : Int) * (30210915483 : Int) * (1276273024747583126341081 : Int) = (912699414320969123289 : Int) * 1129722543259 * 1129722543259 := rfl
  have hBridge6 : (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) = N3.frac (912699414320969123289) (1276273024747583126341081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F00LogY ^ 2) = (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) := pow_two q11EdgeS000G036082F00LogY
  have hBridge8 : (q11EdgeS000G036082F00LogY ^ 2) = N3.frac (912699414320969123289) (1276273024747583126341081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F00LogH2 = N3.frac (22879438531863765108788573306486070276521625145615558735775391701866614176) (114338755211634449904798425589071958529138846555122051221852132597938894255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F00LogH3 = N3.frac (17927572971873280485048854262833432197560928113095) (125423208194772559706426448378860036091635615139197) := rfl
  have hInt19 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125423208194772559706426448378860036091635615139197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22867751042326889980959685117814391705827769311024410244370426519587778851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (912699414320969123289 : Int) * (17927572971873280485048854262833432197560928113095 : Int) * (22867751042326889980959685117814391705827769311024410244370426519587778851 : Int) = (2337497907375025565777637734335714138771166918229698280993036455767065 : Int) * 1276273024747583126341081 * 125423208194772559706426448378860036091635615139197 := rfl
  have hBridge23 : ((q11EdgeS000G036082F00LogY ^ 2) * q11EdgeS000G036082F00LogH3) = N3.frac (2337497907375025565777637734335714138771166918229698280993036455767065) (22867751042326889980959685117814391705827769311024410244370426519587778851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22867751042326889980959685117814391705827769311024410244370426519587778851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114338755211634449904798425589071958529138846555122051221852132597938894255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22867751042326889980959685117814391705827769311024410244370426519587778851 + (2337497907375025565777637734335714138771166918229698280993036455767065 : Int) * 5) * (114338755211634449904798425589071958529138846555122051221852132597938894255 : Int) = (22879438531863765108788573306486070276521625145615558735775391701866614176 : Int) * 5 * 22867751042326889980959685117814391705827769311024410244370426519587778851 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082F00LogY ^ 2) * q11EdgeS000G036082F00LogH3)) = N3.frac (22879438531863765108788573306486070276521625145615558735775391701866614176) (114338755211634449904798425589071958529138846555122051221852132597938894255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114338755211634449904798425589071958529138846555122051221852132597938894255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114338755211634449904798425589071958529138846555122051221852132597938894255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22879438531863765108788573306486070276521625145615558735775391701866614176 : Int) * 114338755211634449904798425589071958529138846555122051221852132597938894255 = (22879438531863765108788573306486070276521625145615558735775391701866614176 : Int) * 114338755211634449904798425589071958529138846555122051221852132597938894255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082F00LogY ^ 2) * q11EdgeS000G036082F00LogH3)) = q11EdgeS000G036082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F00LogY ^ 2) 2 3 q11EdgeS000G036082F00LogH3 q11EdgeS000G036082F00LogH2 q11EdgeS000G036082F00LogH3_exact hBridge32
theorem q11EdgeS000G036082F00LogH1_exact : hsum (q11EdgeS000G036082F00LogY ^ 2) 1 5 = q11EdgeS000G036082F00LogH1 := by
  have hBridge1 : q11EdgeS000G036082F00LogY = N3.frac (30210915483) (1129722543259) := rfl
  have hInt2 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30210915483 : Int) * (30210915483 : Int) * (1276273024747583126341081 : Int) = (912699414320969123289 : Int) * 1129722543259 * 1129722543259 := rfl
  have hBridge6 : (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) = N3.frac (912699414320969123289) (1276273024747583126341081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F00LogY ^ 2) = (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) := pow_two q11EdgeS000G036082F00LogY
  have hBridge8 : (q11EdgeS000G036082F00LogY ^ 2) = N3.frac (912699414320969123289) (1276273024747583126341081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F00LogH1 = N3.frac (145990115110270257461843474897717590199792749944587867603638384948527091390595588039816605738824247) (437782406879478550336904547997388847225965957409839510054357392312357109664537852248321811364168965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F00LogH2 = N3.frac (22879438531863765108788573306486070276521625145615558735775391701866614176) (114338755211634449904798425589071958529138846555122051221852132597938894255) := rfl
  have hInt19 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114338755211634449904798425589071958529138846555122051221852132597938894255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145927468959826183445634849332462949075321985803279836684785797437452369888179284082773937121389655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (912699414320969123289 : Int) * (22879438531863765108788573306486070276521625145615558735775391701866614176 : Int) * (145927468959826183445634849332462949075321985803279836684785797437452369888179284082773937121389655 : Int) = (20882050148024672069541855084880374823588047102676972950862503691573834138767985680889539144864 : Int) * 1276273024747583126341081 * 114338755211634449904798425589071958529138846555122051221852132597938894255 := rfl
  have hBridge23 : ((q11EdgeS000G036082F00LogY ^ 2) * q11EdgeS000G036082F00LogH2) = N3.frac (20882050148024672069541855084880374823588047102676972950862503691573834138767985680889539144864) (145927468959826183445634849332462949075321985803279836684785797437452369888179284082773937121389655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145927468959826183445634849332462949075321985803279836684785797437452369888179284082773937121389655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (437782406879478550336904547997388847225965957409839510054357392312357109664537852248321811364168965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 145927468959826183445634849332462949075321985803279836684785797437452369888179284082773937121389655 + (20882050148024672069541855084880374823588047102676972950862503691573834138767985680889539144864 : Int) * 3) * (437782406879478550336904547997388847225965957409839510054357392312357109664537852248321811364168965 : Int) = (145990115110270257461843474897717590199792749944587867603638384948527091390595588039816605738824247 : Int) * 3 * 145927468959826183445634849332462949075321985803279836684785797437452369888179284082773937121389655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082F00LogY ^ 2) * q11EdgeS000G036082F00LogH2)) = N3.frac (145990115110270257461843474897717590199792749944587867603638384948527091390595588039816605738824247) (437782406879478550336904547997388847225965957409839510054357392312357109664537852248321811364168965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (437782406879478550336904547997388847225965957409839510054357392312357109664537852248321811364168965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (437782406879478550336904547997388847225965957409839510054357392312357109664537852248321811364168965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (145990115110270257461843474897717590199792749944587867603638384948527091390595588039816605738824247 : Int) * 437782406879478550336904547997388847225965957409839510054357392312357109664537852248321811364168965 = (145990115110270257461843474897717590199792749944587867603638384948527091390595588039816605738824247 : Int) * 437782406879478550336904547997388847225965957409839510054357392312357109664537852248321811364168965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082F00LogY ^ 2) * q11EdgeS000G036082F00LogH2)) = q11EdgeS000G036082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F00LogY ^ 2) 1 4 q11EdgeS000G036082F00LogH2 q11EdgeS000G036082F00LogH1 q11EdgeS000G036082F00LogH2_exact hBridge32
theorem q11EdgeS000G036082F00LogH0_exact : hsum (q11EdgeS000G036082F00LogY ^ 2) 0 6 = q11EdgeS000G036082F00LogH0 := by
  have hBridge1 : q11EdgeS000G036082F00LogY = N3.frac (30210915483) (1129722543259) := rfl
  have hInt2 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30210915483 : Int) * (30210915483 : Int) * (1276273024747583126341081 : Int) = (912699414320969123289 : Int) * 1129722543259 * 1129722543259 := rfl
  have hBridge6 : (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) = N3.frac (912699414320969123289) (1276273024747583126341081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F00LogY ^ 2) = (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) := pow_two q11EdgeS000G036082F00LogY
  have hBridge8 : (q11EdgeS000G036082F00LogY ^ 2) = N3.frac (912699414320969123289) (1276273024747583126341081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F00LogH0 = N3.frac (186287707233969009300774661535549245833648275615467312732998685125567451009542919374097467345333419553690665477151983446516) (186243292203116411124567042434550495578641439388910841020821164089098920038129973483353990455174091127939256996262234917055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F00LogH1 = N3.frac (145990115110270257461843474897717590199792749944587867603638384948527091390595588039816605738824247) (437782406879478550336904547997388847225965957409839510054357392312357109664537852248321811364168965) := rfl
  have hInt19 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (437782406879478550336904547997388847225965957409839510054357392312357109664537852248321811364168965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186243292203116411124567042434550495578641439388910841020821164089098920038129973483353990455174091127939256996262234917055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (912699414320969123289 : Int) * (145990115110270257461843474897717590199792749944587867603638384948527091390595588039816605738824247 : Int) * (186243292203116411124567042434550495578641439388910841020821164089098920038129973483353990455174091127939256996262234917055 : Int) = (44415030852598176207619100998750255006836226556471712177521036468530971412945890743476890159328425751408480889748529461 : Int) * 1276273024747583126341081 * 437782406879478550336904547997388847225965957409839510054357392312357109664537852248321811364168965 := rfl
  have hBridge23 : ((q11EdgeS000G036082F00LogY ^ 2) * q11EdgeS000G036082F00LogH1) = N3.frac (44415030852598176207619100998750255006836226556471712177521036468530971412945890743476890159328425751408480889748529461) (186243292203116411124567042434550495578641439388910841020821164089098920038129973483353990455174091127939256996262234917055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186243292203116411124567042434550495578641439388910841020821164089098920038129973483353990455174091127939256996262234917055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (186243292203116411124567042434550495578641439388910841020821164089098920038129973483353990455174091127939256996262234917055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 186243292203116411124567042434550495578641439388910841020821164089098920038129973483353990455174091127939256996262234917055 + (44415030852598176207619100998750255006836226556471712177521036468530971412945890743476890159328425751408480889748529461 : Int) * 1) * (186243292203116411124567042434550495578641439388910841020821164089098920038129973483353990455174091127939256996262234917055 : Int) = (186287707233969009300774661535549245833648275615467312732998685125567451009542919374097467345333419553690665477151983446516 : Int) * 1 * 186243292203116411124567042434550495578641439388910841020821164089098920038129973483353990455174091127939256996262234917055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082F00LogY ^ 2) * q11EdgeS000G036082F00LogH1)) = N3.frac (186287707233969009300774661535549245833648275615467312732998685125567451009542919374097467345333419553690665477151983446516) (186243292203116411124567042434550495578641439388910841020821164089098920038129973483353990455174091127939256996262234917055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (186243292203116411124567042434550495578641439388910841020821164089098920038129973483353990455174091127939256996262234917055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (186243292203116411124567042434550495578641439388910841020821164089098920038129973483353990455174091127939256996262234917055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (186287707233969009300774661535549245833648275615467312732998685125567451009542919374097467345333419553690665477151983446516 : Int) * 186243292203116411124567042434550495578641439388910841020821164089098920038129973483353990455174091127939256996262234917055 = (186287707233969009300774661535549245833648275615467312732998685125567451009542919374097467345333419553690665477151983446516 : Int) * 186243292203116411124567042434550495578641439388910841020821164089098920038129973483353990455174091127939256996262234917055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082F00LogY ^ 2) * q11EdgeS000G036082F00LogH1)) = q11EdgeS000G036082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F00LogY ^ 2) 0 5 q11EdgeS000G036082F00LogH1 q11EdgeS000G036082F00LogH0 q11EdgeS000G036082F00LogH1_exact hBridge32
theorem q11EdgeS000G036082F00LogP0_exact : (q11EdgeS000G036082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G036082F00LogP0 := by
  have hBridge1 : q11EdgeS000G036082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G036082F00LogP1_exact : (q11EdgeS000G036082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G036082F00LogP1 := by
  have hBridge1 : q11EdgeS000G036082F00LogP1 = N3.frac (912699414320969123289) (1276273024747583126341081) := rfl
  have hBridge2 : q11EdgeS000G036082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082F00LogY = N3.frac (30210915483) (1129722543259) := rfl
  have hInt4 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30210915483 : Int) * (30210915483 : Int) * (1276273024747583126341081 : Int) = (912699414320969123289 : Int) * 1129722543259 * 1129722543259 := rfl
  have hBridge8 : (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) = N3.frac (912699414320969123289) (1276273024747583126341081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F00LogY ^ 2) = (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) := pow_two q11EdgeS000G036082F00LogY
  have hBridge10 : (q11EdgeS000G036082F00LogY ^ 2) = N3.frac (912699414320969123289) (1276273024747583126341081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (912699414320969123289 : Int) * (1276273024747583126341081 : Int) = (912699414320969123289 : Int) * 1 * 1276273024747583126341081 := rfl
  have hBridge15 : (q11EdgeS000G036082F00LogP0 * (q11EdgeS000G036082F00LogY ^ 2)) = N3.frac (912699414320969123289) (1276273024747583126341081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (912699414320969123289 : Int) * 1276273024747583126341081 = (912699414320969123289 : Int) * 1276273024747583126341081 := rfl
  have hBridge19 : (q11EdgeS000G036082F00LogP0 * (q11EdgeS000G036082F00LogY ^ 2)) = q11EdgeS000G036082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F00LogY ^ 2) 0 q11EdgeS000G036082F00LogP0 q11EdgeS000G036082F00LogP1 q11EdgeS000G036082F00LogP0_exact hBridge19
theorem q11EdgeS000G036082F00LogP2_exact : (q11EdgeS000G036082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G036082F00LogP2 := by
  have hBridge1 : q11EdgeS000G036082F00LogP2 = N3.frac (833020220901840057578949283396909282177521) (1628872833698344931252291537387792676514748248561) := rfl
  have hBridge2 : q11EdgeS000G036082F00LogP1 = N3.frac (912699414320969123289) (1276273024747583126341081) := rfl
  have hBridge3 : q11EdgeS000G036082F00LogY = N3.frac (30210915483) (1129722543259) := rfl
  have hInt4 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30210915483 : Int) * (30210915483 : Int) * (1276273024747583126341081 : Int) = (912699414320969123289 : Int) * 1129722543259 * 1129722543259 := rfl
  have hBridge8 : (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) = N3.frac (912699414320969123289) (1276273024747583126341081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F00LogY ^ 2) = (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) := pow_two q11EdgeS000G036082F00LogY
  have hBridge10 : (q11EdgeS000G036082F00LogY ^ 2) = N3.frac (912699414320969123289) (1276273024747583126341081) := hBridge9.trans hBridge8
  have hInt11 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1628872833698344931252291537387792676514748248561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (912699414320969123289 : Int) * (912699414320969123289 : Int) * (1628872833698344931252291537387792676514748248561 : Int) = (833020220901840057578949283396909282177521 : Int) * 1276273024747583126341081 * 1276273024747583126341081 := rfl
  have hBridge15 : (q11EdgeS000G036082F00LogP1 * (q11EdgeS000G036082F00LogY ^ 2)) = N3.frac (833020220901840057578949283396909282177521) (1628872833698344931252291537387792676514748248561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1628872833698344931252291537387792676514748248561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1628872833698344931252291537387792676514748248561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (833020220901840057578949283396909282177521 : Int) * 1628872833698344931252291537387792676514748248561 = (833020220901840057578949283396909282177521 : Int) * 1628872833698344931252291537387792676514748248561 := rfl
  have hBridge19 : (q11EdgeS000G036082F00LogP1 * (q11EdgeS000G036082F00LogY ^ 2)) = q11EdgeS000G036082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F00LogY ^ 2) 1 q11EdgeS000G036082F00LogP1 q11EdgeS000G036082F00LogP2 q11EdgeS000G036082F00LogP1_exact hBridge19
theorem q11EdgeS000G036082F00LogP3_exact : (q11EdgeS000G036082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G036082F00LogP3 := by
  have hBridge1 : q11EdgeS000G036082F00LogP3 = N3.frac (760297067734633742058905985900095662648284836785479228233386569) (2078886458393353634632698647074035609620706301002219113124584229053434441) := rfl
  have hBridge2 : q11EdgeS000G036082F00LogP2 = N3.frac (833020220901840057578949283396909282177521) (1628872833698344931252291537387792676514748248561) := rfl
  have hBridge3 : q11EdgeS000G036082F00LogY = N3.frac (30210915483) (1129722543259) := rfl
  have hInt4 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30210915483 : Int) * (30210915483 : Int) * (1276273024747583126341081 : Int) = (912699414320969123289 : Int) * 1129722543259 * 1129722543259 := rfl
  have hBridge8 : (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) = N3.frac (912699414320969123289) (1276273024747583126341081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F00LogY ^ 2) = (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) := pow_two q11EdgeS000G036082F00LogY
  have hBridge10 : (q11EdgeS000G036082F00LogY ^ 2) = N3.frac (912699414320969123289) (1276273024747583126341081) := hBridge9.trans hBridge8
  have hInt11 : (1628872833698344931252291537387792676514748248561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2078886458393353634632698647074035609620706301002219113124584229053434441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (833020220901840057578949283396909282177521 : Int) * (912699414320969123289 : Int) * (2078886458393353634632698647074035609620706301002219113124584229053434441 : Int) = (760297067734633742058905985900095662648284836785479228233386569 : Int) * 1628872833698344931252291537387792676514748248561 * 1276273024747583126341081 := rfl
  have hBridge15 : (q11EdgeS000G036082F00LogP2 * (q11EdgeS000G036082F00LogY ^ 2)) = N3.frac (760297067734633742058905985900095662648284836785479228233386569) (2078886458393353634632698647074035609620706301002219113124584229053434441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2078886458393353634632698647074035609620706301002219113124584229053434441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2078886458393353634632698647074035609620706301002219113124584229053434441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (760297067734633742058905985900095662648284836785479228233386569 : Int) * 2078886458393353634632698647074035609620706301002219113124584229053434441 = (760297067734633742058905985900095662648284836785479228233386569 : Int) * 2078886458393353634632698647074035609620706301002219113124584229053434441 := rfl
  have hBridge19 : (q11EdgeS000G036082F00LogP2 * (q11EdgeS000G036082F00LogY ^ 2)) = q11EdgeS000G036082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F00LogY ^ 2) 2 q11EdgeS000G036082F00LogP2 q11EdgeS000G036082F00LogP3 q11EdgeS000G036082F00LogP2_exact hBridge19
theorem q11EdgeS000G036082F00LogP4_exact : (q11EdgeS000G036082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G036082F00LogP4 := by
  have hBridge1 : q11EdgeS000G036082F00LogP4 = N3.frac (693922688431350407151773488302273993931859159020644023340371901613560989331357705441) (2653226708360476062647906351499326346824036105514178848814287226135497634330532437868617038570721) := rfl
  have hBridge2 : q11EdgeS000G036082F00LogP3 = N3.frac (760297067734633742058905985900095662648284836785479228233386569) (2078886458393353634632698647074035609620706301002219113124584229053434441) := rfl
  have hBridge3 : q11EdgeS000G036082F00LogY = N3.frac (30210915483) (1129722543259) := rfl
  have hInt4 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30210915483 : Int) * (30210915483 : Int) * (1276273024747583126341081 : Int) = (912699414320969123289 : Int) * 1129722543259 * 1129722543259 := rfl
  have hBridge8 : (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) = N3.frac (912699414320969123289) (1276273024747583126341081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F00LogY ^ 2) = (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) := pow_two q11EdgeS000G036082F00LogY
  have hBridge10 : (q11EdgeS000G036082F00LogY ^ 2) = N3.frac (912699414320969123289) (1276273024747583126341081) := hBridge9.trans hBridge8
  have hInt11 : (2078886458393353634632698647074035609620706301002219113124584229053434441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2653226708360476062647906351499326346824036105514178848814287226135497634330532437868617038570721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (760297067734633742058905985900095662648284836785479228233386569 : Int) * (912699414320969123289 : Int) * (2653226708360476062647906351499326346824036105514178848814287226135497634330532437868617038570721 : Int) = (693922688431350407151773488302273993931859159020644023340371901613560989331357705441 : Int) * 2078886458393353634632698647074035609620706301002219113124584229053434441 * 1276273024747583126341081 := rfl
  have hBridge15 : (q11EdgeS000G036082F00LogP3 * (q11EdgeS000G036082F00LogY ^ 2)) = N3.frac (693922688431350407151773488302273993931859159020644023340371901613560989331357705441) (2653226708360476062647906351499326346824036105514178848814287226135497634330532437868617038570721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2653226708360476062647906351499326346824036105514178848814287226135497634330532437868617038570721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2653226708360476062647906351499326346824036105514178848814287226135497634330532437868617038570721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (693922688431350407151773488302273993931859159020644023340371901613560989331357705441 : Int) * 2653226708360476062647906351499326346824036105514178848814287226135497634330532437868617038570721 = (693922688431350407151773488302273993931859159020644023340371901613560989331357705441 : Int) * 2653226708360476062647906351499326346824036105514178848814287226135497634330532437868617038570721 := rfl
  have hBridge19 : (q11EdgeS000G036082F00LogP3 * (q11EdgeS000G036082F00LogY ^ 2)) = q11EdgeS000G036082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F00LogY ^ 2) 3 q11EdgeS000G036082F00LogP3 q11EdgeS000G036082F00LogP4 q11EdgeS000G036082F00LogP3_exact hBridge19
theorem q11EdgeS000G036082F00LogP5_exact : (q11EdgeS000G036082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G036082F00LogP5 := by
  have hBridge1 : q11EdgeS000G036082F00LogP5 = N3.frac (633342831315325852772241514680079261230941591226047954282040705168479591916104864799402676605452475115449) (3386241676420298384083037135173645374157117079798378927651293892529071273420544972424618008275892565962531945386586089401) := rfl
  have hBridge2 : q11EdgeS000G036082F00LogP4 = N3.frac (693922688431350407151773488302273993931859159020644023340371901613560989331357705441) (2653226708360476062647906351499326346824036105514178848814287226135497634330532437868617038570721) := rfl
  have hBridge3 : q11EdgeS000G036082F00LogY = N3.frac (30210915483) (1129722543259) := rfl
  have hInt4 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30210915483 : Int) * (30210915483 : Int) * (1276273024747583126341081 : Int) = (912699414320969123289 : Int) * 1129722543259 * 1129722543259 := rfl
  have hBridge8 : (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) = N3.frac (912699414320969123289) (1276273024747583126341081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F00LogY ^ 2) = (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) := pow_two q11EdgeS000G036082F00LogY
  have hBridge10 : (q11EdgeS000G036082F00LogY ^ 2) = N3.frac (912699414320969123289) (1276273024747583126341081) := hBridge9.trans hBridge8
  have hInt11 : (2653226708360476062647906351499326346824036105514178848814287226135497634330532437868617038570721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3386241676420298384083037135173645374157117079798378927651293892529071273420544972424618008275892565962531945386586089401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (693922688431350407151773488302273993931859159020644023340371901613560989331357705441 : Int) * (912699414320969123289 : Int) * (3386241676420298384083037135173645374157117079798378927651293892529071273420544972424618008275892565962531945386586089401 : Int) = (633342831315325852772241514680079261230941591226047954282040705168479591916104864799402676605452475115449 : Int) * 2653226708360476062647906351499326346824036105514178848814287226135497634330532437868617038570721 * 1276273024747583126341081 := rfl
  have hBridge15 : (q11EdgeS000G036082F00LogP4 * (q11EdgeS000G036082F00LogY ^ 2)) = N3.frac (633342831315325852772241514680079261230941591226047954282040705168479591916104864799402676605452475115449) (3386241676420298384083037135173645374157117079798378927651293892529071273420544972424618008275892565962531945386586089401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3386241676420298384083037135173645374157117079798378927651293892529071273420544972424618008275892565962531945386586089401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3386241676420298384083037135173645374157117079798378927651293892529071273420544972424618008275892565962531945386586089401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (633342831315325852772241514680079261230941591226047954282040705168479591916104864799402676605452475115449 : Int) * 3386241676420298384083037135173645374157117079798378927651293892529071273420544972424618008275892565962531945386586089401 = (633342831315325852772241514680079261230941591226047954282040705168479591916104864799402676605452475115449 : Int) * 3386241676420298384083037135173645374157117079798378927651293892529071273420544972424618008275892565962531945386586089401 := rfl
  have hBridge19 : (q11EdgeS000G036082F00LogP4 * (q11EdgeS000G036082F00LogY ^ 2)) = q11EdgeS000G036082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F00LogY ^ 2) 4 q11EdgeS000G036082F00LogP4 q11EdgeS000G036082F00LogP5 q11EdgeS000G036082F00LogP4_exact hBridge19
theorem q11EdgeS000G036082F00LogP6_exact : (q11EdgeS000G036082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G036082F00LogP6 := by
  have hBridge1 : q11EdgeS000G036082F00LogP6 = N3.frac (578051631205882248352928259588643388361267772770567638904908568837596653388526272919364720582280137203651956141846754589591761) (4321768906891260852640721124673022485007740017286305723817941292891601811183791876302603719585463061182466886418321620254180284270917217484982481) := rfl
  have hBridge2 : q11EdgeS000G036082F00LogP5 = N3.frac (633342831315325852772241514680079261230941591226047954282040705168479591916104864799402676605452475115449) (3386241676420298384083037135173645374157117079798378927651293892529071273420544972424618008275892565962531945386586089401) := rfl
  have hBridge3 : q11EdgeS000G036082F00LogY = N3.frac (30210915483) (1129722543259) := rfl
  have hInt4 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30210915483 : Int) * (30210915483 : Int) * (1276273024747583126341081 : Int) = (912699414320969123289 : Int) * 1129722543259 * 1129722543259 := rfl
  have hBridge8 : (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) = N3.frac (912699414320969123289) (1276273024747583126341081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F00LogY ^ 2) = (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) := pow_two q11EdgeS000G036082F00LogY
  have hBridge10 : (q11EdgeS000G036082F00LogY ^ 2) = N3.frac (912699414320969123289) (1276273024747583126341081) := hBridge9.trans hBridge8
  have hInt11 : (3386241676420298384083037135173645374157117079798378927651293892529071273420544972424618008275892565962531945386586089401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4321768906891260852640721124673022485007740017286305723817941292891601811183791876302603719585463061182466886418321620254180284270917217484982481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (633342831315325852772241514680079261230941591226047954282040705168479591916104864799402676605452475115449 : Int) * (912699414320969123289 : Int) * (4321768906891260852640721124673022485007740017286305723817941292891601811183791876302603719585463061182466886418321620254180284270917217484982481 : Int) = (578051631205882248352928259588643388361267772770567638904908568837596653388526272919364720582280137203651956141846754589591761 : Int) * 3386241676420298384083037135173645374157117079798378927651293892529071273420544972424618008275892565962531945386586089401 * 1276273024747583126341081 := rfl
  have hBridge15 : (q11EdgeS000G036082F00LogP5 * (q11EdgeS000G036082F00LogY ^ 2)) = N3.frac (578051631205882248352928259588643388361267772770567638904908568837596653388526272919364720582280137203651956141846754589591761) (4321768906891260852640721124673022485007740017286305723817941292891601811183791876302603719585463061182466886418321620254180284270917217484982481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4321768906891260852640721124673022485007740017286305723817941292891601811183791876302603719585463061182466886418321620254180284270917217484982481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4321768906891260852640721124673022485007740017286305723817941292891601811183791876302603719585463061182466886418321620254180284270917217484982481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (578051631205882248352928259588643388361267772770567638904908568837596653388526272919364720582280137203651956141846754589591761 : Int) * 4321768906891260852640721124673022485007740017286305723817941292891601811183791876302603719585463061182466886418321620254180284270917217484982481 = (578051631205882248352928259588643388361267772770567638904908568837596653388526272919364720582280137203651956141846754589591761 : Int) * 4321768906891260852640721124673022485007740017286305723817941292891601811183791876302603719585463061182466886418321620254180284270917217484982481 := rfl
  have hBridge19 : (q11EdgeS000G036082F00LogP5 * (q11EdgeS000G036082F00LogY ^ 2)) = q11EdgeS000G036082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F00LogY ^ 2) 5 q11EdgeS000G036082F00LogP5 q11EdgeS000G036082F00LogP6 q11EdgeS000G036082F00LogP5_exact hBridge19
def q11EdgeS000G036082F00LogPositive : QI := ⟨((2345190215371 : Rat) / 1099511627776), ((2345190215373 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G036082F00LogPositive_exact : logPos q11EdgeS000G036082F00LogArgument q11EdgeS000G036082F00LogK = q11EdgeS000G036082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G036082F00LogArgument q11EdgeS000G036082F00LogK q11EdgeS000G036082F00LogDown q11EdgeS000G036082F00LogUp q11EdgeS000G036082F00LogY q11EdgeS000G036082F00LogH0 q11EdgeS000G036082F00LogP6 q11EdgeS000G036082F00LogPositive
    q11EdgeS000G036082F00LogDown_exact q11EdgeS000G036082F00LogUp_exact q11EdgeS000G036082F00LogY_exact q11EdgeS000G036082F00LogH0_exact q11EdgeS000G036082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F00LogDown = N3.frac (579966729371) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G036082F00LogUp = N3.frac (1159933458743) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G036082F00LogY = N3.frac (30210915483) (1129722543259) := rfl
  have hBridge7 : q11EdgeS000G036082F00LogH0 = N3.frac (186287707233969009300774661535549245833648275615467312732998685125567451009542919374097467345333419553690665477151983446516) (186243292203116411124567042434550495578641439388910841020821164089098920038129973483353990455174091127939256996262234917055) := rfl
  have hBridge8 : q11EdgeS000G036082F00LogP6 = N3.frac (578051631205882248352928259588643388361267772770567638904908568837596653388526272919364720582280137203651956141846754589591761) (4321768906891260852640721124673022485007740017286305723817941292891601811183791876302603719585463061182466886418321620254180284270917217484982481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (579966729371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579966729370 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G036082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1129722543259 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129722543258 rfl
  have hInt15 : (0 : Int) * 1129722543259 ≤ (30210915483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30210915483 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G036082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (186243292203116411124567042434550495578641439388910841020821164089098920038129973483353990455174091127939256996262234917055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (210403245732633757181286519434412160917561641746488854120038709267349792023106470898012901398405685264659365365484181087390687514382245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30210915483 : Int) * (186287707233969009300774661535549245833648275615467312732998685125567451009542919374097467345333419553690665477151983446516 : Int) * (210403245732633757181286519434412160917561641746488854120038709267349792023106470898012901398405685264659365365484181087390687514382245 : Int) = (5627922178767285446626944226078409265864737932167572792525753021478647504865044163671941845374220312591928275456264439448509926807228 : Int) * 1129722543259 * 186243292203116411124567042434550495578641439388910841020821164089098920038129973483353990455174091127939256996262234917055 := rfl
  have hBridge21 : (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogH0) = N3.frac (5627922178767285446626944226078409265864737932167572792525753021478647504865044163671941845374220312591928275456264439448509926807228) (210403245732633757181286519434412160917561641746488854120038709267349792023106470898012901398405685264659365365484181087390687514382245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (210403245732633757181286519434412160917561641746488854120038709267349792023106470898012901398405685264659365365484181087390687514382245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (210403245732633757181286519434412160917561641746488854120038709267349792023106470898012901398405685264659365365484181087390687514382245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5627922178767285446626944226078409265864737932167572792525753021478647504865044163671941845374220312591928275456264439448509926807228 : Int) * (210403245732633757181286519434412160917561641746488854120038709267349792023106470898012901398405685264659365365484181087390687514382245 : Int) = (11255844357534570893253888452156818531729475864335145585051506042957295009730088327343883690748440625183856550912528878897019853614456 : Int) * 1 * 210403245732633757181286519434412160917561641746488854120038709267349792023106470898012901398405685264659365365484181087390687514382245 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogH0)) = N3.frac (11255844357534570893253888452156818531729475864335145585051506042957295009730088327343883690748440625183856550912528878897019853614456) (210403245732633757181286519434412160917561641746488854120038709267349792023106470898012901398405685264659365365484181087390687514382245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4321768906891260852640721124673022485007740017286305723817941292891601811183791876302603719585463061182466886418321620254180284270917217484982481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4882399760870863581806460295153373776549436250628553925864213488899055016332884067975921007573722598684256010784057386207778156772836193505786032074379645579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30210915483 : Int) * (578051631205882248352928259588643388361267772770567638904908568837596653388526272919364720582280137203651956141846754589591761 : Int) * (4882399760870863581806460295153373776549436250628553925864213488899055016332884067975921007573722598684256010784057386207778156772836193505786032074379645579 : Int) = (17463468975171193977440331605994789752409006553903267688891055446995120048364412793091919247563175772489173205948955062443999043044135563 : Int) * 1129722543259 * 4321768906891260852640721124673022485007740017286305723817941292891601811183791876302603719585463061182466886418321620254180284270917217484982481 := rfl
  have hBridge31 : (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogP6) = N3.frac (17463468975171193977440331605994789752409006553903267688891055446995120048364412793091919247563175772489173205948955062443999043044135563) (4882399760870863581806460295153373776549436250628553925864213488899055016332884067975921007573722598684256010784057386207778156772836193505786032074379645579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1129722543259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (30210915483 : Int) * (30210915483 : Int) * (1276273024747583126341081 : Int) = (912699414320969123289 : Int) * 1129722543259 * 1129722543259 := rfl
  have hBridge36 : (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) = N3.frac (912699414320969123289) (1276273024747583126341081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G036082F00LogY ^ 2) = (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogY) := pow_two q11EdgeS000G036082F00LogY
  have hBridge38 : (q11EdgeS000G036082F00LogY ^ 2) = N3.frac (912699414320969123289) (1276273024747583126341081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1276273024747583126341081 - (912699414320969123289 : Int) * 1) * (1276273024747583126341081 : Int) = (1275360325333262157217792 : Int) * 1 * 1276273024747583126341081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G036082F00LogY ^ 2)) = N3.frac (1275360325333262157217792) (1276273024747583126341081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4882399760870863581806460295153373776549436250628553925864213488899055016332884067975921007573722598684256010784057386207778156772836193505786032074379645579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1276273024747583126341081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4878908216886292567694170440869859390500637891643868688342979364428026915158469603017623236692537096084812728737140290019754266737417071774011147387905507328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1275360325333262157217792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (17463468975171193977440331605994789752409006553903267688891055446995120048364412793091919247563175772489173205948955062443999043044135563 : Int) * 1276273024747583126341081 * (4878908216886292567694170440869859390500637891643868688342979364428026915158469603017623236692537096084812728737140290019754266737417071774011147387905507328 : Int) = (17463468975171193977440331605994789752409006553903267688891055446995120048364412793091919247563175772489173205948955062443999043044135563 : Int) * 4882399760870863581806460295153373776549436250628553925864213488899055016332884067975921007573722598684256010784057386207778156772836193505786032074379645579 * (1275360325333262157217792 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogP6) / ((1 : Rat) - (q11EdgeS000G036082F00LogY ^ 2))) = N3.frac (17463468975171193977440331605994789752409006553903267688891055446995120048364412793091919247563175772489173205948955062443999043044135563) (4878908216886292567694170440869859390500637891643868688342979364428026915158469603017623236692537096084812728737140290019754266737417071774011147387905507328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4878908216886292567694170440869859390500637891643868688342979364428026915158469603017623236692537096084812728737140290019754266737417071774011147387905507328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2439454108443146283847085220434929695250318945821934344171489682214013457579234801508811618346268548042406364368570145009877133368708535887005573693952753664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (17463468975171193977440331605994789752409006553903267688891055446995120048364412793091919247563175772489173205948955062443999043044135563 : Int) * (2439454108443146283847085220434929695250318945821934344171489682214013457579234801508811618346268548042406364368570145009877133368708535887005573693952753664 : Int) = (17463468975171193977440331605994789752409006553903267688891055446995120048364412793091919247563175772489173205948955062443999043044135563 : Int) * 1 * 4878908216886292567694170440869859390500637891643868688342979364428026915158469603017623236692537096084812728737140290019754266737417071774011147387905507328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogP6) / ((1 : Rat) - (q11EdgeS000G036082F00LogY ^ 2)))) = N3.frac (17463468975171193977440331605994789752409006553903267688891055446995120048364412793091919247563175772489173205948955062443999043044135563) (2439454108443146283847085220434929695250318945821934344171489682214013457579234801508811618346268548042406364368570145009877133368708535887005573693952753664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G036082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G036082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G036082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G036082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1159933458743 : Int) * 549755813888 - (579966729371 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G036082F00LogUp - q11EdgeS000G036082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1159933458742 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (579966729371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1159933458742 : Int) = (1 : Int) * 1099511627776 * (579966729371 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G036082F00LogUp - q11EdgeS000G036082F00LogDown) / q11EdgeS000G036082F00LogDown) = N3.frac (1) (1159933458742) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (210403245732633757181286519434412160917561641746488854120038709267349792023106470898012901398405685264659365365484181087390687514382245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2439454108443146283847085220434929695250318945821934344171489682214013457579234801508811618346268548042406364368570145009877133368708535887005573693952753664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (134169975964373045611589687123921133238767542020206388929431932521770740166857914082984639009044770142332350040271357975543242335278969473785306553167401451520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((11255844357534570893253888452156818531729475864335145585051506042957295009730088327343883690748440625183856550912528878897019853614456 : Int) * 2439454108443146283847085220434929695250318945821934344171489682214013457579234801508811618346268548042406364368570145009877133368708535887005573693952753664 - (17463468975171193977440331605994789752409006553903267688891055446995120048364412793091919247563175772489173205948955062443999043044135563 : Int) * 210403245732633757181286519434412160917561641746488854120038709267349792023106470898012901398405685264659365365484181087390687514382245) * (134169975964373045611589687123921133238767542020206388929431932521770740166857914082984639009044770142332350040271357975543242335278969473785306553167401451520 : Int) = (7177628660862926751567260524429506287130407096836288099099404581892346083093123955103139551902662739131200371101958739481956003912577039434738853082568344611 : Int) * 210403245732633757181286519434412160917561641746488854120038709267349792023106470898012901398405685264659365365484181087390687514382245 * 2439454108443146283847085220434929695250318945821934344171489682214013457579234801508811618346268548042406364368570145009877133368708535887005573693952753664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogP6) / ((1 : Rat) - (q11EdgeS000G036082F00LogY ^ 2))))) = N3.frac (7177628660862926751567260524429506287130407096836288099099404581892346083093123955103139551902662739131200371101958739481956003912577039434738853082568344611) (134169975964373045611589687123921133238767542020206388929431932521770740166857914082984639009044770142332350040271357975543242335278969473785306553167401451520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G036082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (134169975964373045611589687123921133238767542020206388929431932521770740166857914082984639009044770142332350040271357975543242335278969473785306553167401451520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (12795446011006645737799614632026780437351946069737090008681481601883958832441131027506317044167019857629046443965087697557758554008385608080416350666752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((7177628660862926751567260524429506287130407096836288099099404581892346083093123955103139551902662739131200371101958739481956003912577039434738853082568344611 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 134169975964373045611589687123921133238767542020206388929431932521770740166857914082984639009044770142332350040271357975543242335278969473785306553167401451520) * (12795446011006645737799614632026780437351946069737090008681481601883958832441131027506317044167019857629046443965087697557758554008385608080416350666752000000000000000000000 : Int) = (27291893990265402218832828077860161066174420518723477991207059938050498775904993853704214078791704178541342522385090447052228168387724713887160777321616644018415378790632627 : Int) * 134169975964373045611589687123921133238767542020206388929431932521770740166857914082984639009044770142332350040271357975543242335278969473785306553167401451520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogP6) / ((1 : Rat) - (q11EdgeS000G036082F00LogY ^ 2))))) + ((q11EdgeS000G036082F00LogK : Rat) * L2.lo)) = N3.frac (27291893990265402218832828077860161066174420518723477991207059938050498775904993853704214078791704178541342522385090447052228168387724713887160777321616644018415378790632627) (12795446011006645737799614632026780437351946069737090008681481601883958832441131027506317044167019857629046443965087697557758554008385608080416350666752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (210403245732633757181286519434412160917561641746488854120038709267349792023106470898012901398405685264659365365484181087390687514382245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2439454108443146283847085220434929695250318945821934344171489682214013457579234801508811618346268548042406364368570145009877133368708535887005573693952753664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (134169975964373045611589687123921133238767542020206388929431932521770740166857914082984639009044770142332350040271357975543242335278969473785306553167401451520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((11255844357534570893253888452156818531729475864335145585051506042957295009730088327343883690748440625183856550912528878897019853614456 : Int) * 2439454108443146283847085220434929695250318945821934344171489682214013457579234801508811618346268548042406364368570145009877133368708535887005573693952753664 + (17463468975171193977440331605994789752409006553903267688891055446995120048364412793091919247563175772489173205948955062443999043044135563 : Int) * 210403245732633757181286519434412160917561641746488854120038709267349792023106470898012901398405685264659365365484181087390687514382245) * (134169975964373045611589687123921133238767542020206388929431932521770740166857914082984639009044770142332350040271357975543242335278969473785306553167401451520 : Int) = (7177628660862926753488242111698337624648843573495714971864395302821705528871140054272602757222748146371311488333908074455765056566962096303578747817423256541 : Int) * 210403245732633757181286519434412160917561641746488854120038709267349792023106470898012901398405685264659365365484181087390687514382245 * 2439454108443146283847085220434929695250318945821934344171489682214013457579234801508811618346268548042406364368570145009877133368708535887005573693952753664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogP6) / ((1 : Rat) - (q11EdgeS000G036082F00LogY ^ 2))))) = N3.frac (7177628660862926753488242111698337624648843573495714971864395302821705528871140054272602757222748146371311488333908074455765056566962096303578747817423256541) (134169975964373045611589687123921133238767542020206388929431932521770740166857914082984639009044770142332350040271357975543242335278969473785306553167401451520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (134169975964373045611589687123921133238767542020206388929431932521770740166857914082984639009044770142332350040271357975543242335278969473785306553167401451520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1159933458742 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (134169975964373045611589687123921133238767542020206388929431932521770740166857914082984639009044770142332350040271357975543242335278969473785306553167401451520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7177628660862926753488242111698337624648843573495714971864395302821705528871140054272602757222748146371311488333908074455765056566962096303578747817423256541 : Int) * 1159933458742 + (1 : Int) * 134169975964373045611589687123921133238767542020206388929431932521770740166857914082984639009044770142332350040271357975543242335278969473785306553167401451520) * (134169975964373045611589687123921133238767542020206388929431932521770740166857914082984639009044770142332350040271357975543242335278969473785306553167401451520 : Int) = (7177628660978597161090663045719359159903431560455793897095145760584787911534476947371053185233364615221516299182187252545348371123849740572279838622934875101 : Int) * 134169975964373045611589687123921133238767542020206388929431932521770740166857914082984639009044770142332350040271357975543242335278969473785306553167401451520 * 1159933458742 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogP6) / ((1 : Rat) - (q11EdgeS000G036082F00LogY ^ 2))))) + ((q11EdgeS000G036082F00LogUp - q11EdgeS000G036082F00LogDown) / q11EdgeS000G036082F00LogDown)) = N3.frac (7177628660978597161090663045719359159903431560455793897095145760584787911534476947371053185233364615221516299182187252545348371123849740572279838622934875101) (134169975964373045611589687123921133238767542020206388929431932521770740166857914082984639009044770142332350040271357975543242335278969473785306553167401451520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G036082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (134169975964373045611589687123921133238767542020206388929431932521770740166857914082984639009044770142332350040271357975543242335278969473785306553167401451520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12795446011006645737799614632026780437351946069737090008681481601883958832441131027506317044167019857629046443965087697557758554008385608080416350666752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7177628660978597161090663045719359159903431560455793897095145760584787911534476947371053185233364615221516299182187252545348371123849740572279838622934875101 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 134169975964373045611589687123921133238767542020206388929431932521770740166857914082984639009044770142332350040271357975543242335278969473785306553167401451520) * (12795446011006645737799614632026780437351946069737090008681481601883958832441131027506317044167019857629046443965087697557758554008385608080416350666752000000000000000000000 : Int) = (27291893990276433408744280604828446818433464548435322358969820463253541854826278413891861502901284754325956116927342303235317369106803423972473688598071897515668407627789133 : Int) * 134169975964373045611589687123921133238767542020206388929431932521770740166857914082984639009044770142332350040271357975543242335278969473785306553167401451520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogP6) / ((1 : Rat) - (q11EdgeS000G036082F00LogY ^ 2))))) + ((q11EdgeS000G036082F00LogUp - q11EdgeS000G036082F00LogDown) / q11EdgeS000G036082F00LogDown)) + ((q11EdgeS000G036082F00LogK : Rat) * L2.hi)) = N3.frac (27291893990276433408744280604828446818433464548435322358969820463253541854826278413891861502901284754325956116927342303235317369106803423972473688598071897515668407627789133) (12795446011006645737799614632026780437351946069737090008681481601883958832441131027506317044167019857629046443965087697557758554008385608080416350666752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (12795446011006645737799614632026780437351946069737090008681481601883958832441131027506317044167019857629046443965087697557758554008385608080416350666752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345190215371 : Int) * 12795446011006645737799614632026780437351946069737090008681481601883958832441131027506317044167019857629046443965087697557758554008385608080416350666752000000000000000000000 ≤ (27291893990265402218832828077860161066174420518723477991207059938050498775904993853704214078791704178541342522385090447052228168387724713887160777321616644018415378790632627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6065937541667528189894832657836781462482468933648989887486135581281463537225435129981561384755258752150814711000640324802846108927599352402199407497234854200106013585047552 rfl
  have hInt114 : (27291893990265402218832828077860161066174420518723477991207059938050498775904993853704214078791704178541342522385090447052228168387724713887160777321616644018415378790632627 : Int) * 1099511627776 < ((2345190215371 : Int)+1) * 12795446011006645737799614632026780437351946069737090008681481601883958832441131027506317044167019857629046443965087697557758554008385608080416350666752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6729508469339117547904781974189998974869477136088100121195346020602495295215695897524755659411761105478231732964447372754912445080786255678216943169517145799893986414952447 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogP6) / ((1 : Rat) - (q11EdgeS000G036082F00LogY ^ 2))))) + ((q11EdgeS000G036082F00LogK : Rat) * L2.lo))) = N3.frac (2345190215371) 1099511627776 := root129_rdn_cert (2345190215371 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12795446011006645737799614632026780437351946069737090008681481601883958832441131027506317044167019857629046443965087697557758554008385608080416350666752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345190215373 : Int)-1) * 12795446011006645737799614632026780437351946069737090008681481601883958832441131027506317044167019857629046443965087697557758554008385608080416350666752000000000000000000000 < (27291893990276433408744280604828446818433464548435322358969820463253541854826278413891861502901284754325956116927342303235317369106803423972473688598071897515668407627789133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5399413106508239683543623820460171351255031889922304340079222592789925649600767393173610618160060604851576267461409994086109779888000652206564772821877335488324356913758207 rfl
  have hInt118 : (27291893990276433408744280604828446818433464548435322358969820463253541854826278413891861502901284754325956116927342303235317369106803423972473688598071897515668407627789133 : Int) * 1099511627776 ≤ (2345190215373 : Int) * 12795446011006645737799614632026780437351946069737090008681481601883958832441131027506317044167019857629046443965087697557758554008385608080416350666752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7396032904498406054255990811566609086096914179814785668602259009094033182840363634332706426006959252777470176503677703471648774120384955873851577844874664511675643086241792 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogP6) / ((1 : Rat) - (q11EdgeS000G036082F00LogY ^ 2))))) + ((q11EdgeS000G036082F00LogUp - q11EdgeS000G036082F00LogDown) / q11EdgeS000G036082F00LogDown)) + ((q11EdgeS000G036082F00LogK : Rat) * L2.hi))) = N3.frac (2345190215373) 1099511627776 := root129_rup_cert (2345190215373 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G036082F00LogPositive.lo = N3.frac (2345190215371) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G036082F00LogPositive.hi = N3.frac (2345190215373) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345190215371 : Int) * 1099511627776 = (2345190215371 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogP6) / ((1 : Rat) - (q11EdgeS000G036082F00LogY ^ 2))))) + ((q11EdgeS000G036082F00LogK : Rat) * L2.lo))) = q11EdgeS000G036082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345190215373 : Int) * 1099511627776 = (2345190215373 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082F00LogY * q11EdgeS000G036082F00LogP6) / ((1 : Rat) - (q11EdgeS000G036082F00LogY ^ 2))))) + ((q11EdgeS000G036082F00LogUp - q11EdgeS000G036082F00LogDown) / q11EdgeS000G036082F00LogDown)) + ((q11EdgeS000G036082F00LogK : Rat) * L2.hi))) = q11EdgeS000G036082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G036082F00LogValue : QI := ⟨((2345190215371 : Rat) / 1099511627776), ((2345190215373 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G036082F00LogValue_exact : logI q11EdgeS000G036082F00LogArgument = q11EdgeS000G036082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G036082F00LogArgument q11EdgeS000G036082F00LogK q11EdgeS000G036082F00LogPositive q11EdgeS000G036082F00LogValue q11EdgeS000G036082F00LogK_exact q11EdgeS000G036082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F00LogArgument = N3.frac (338114701405108132660407112482374360275401) (40062755638585110169598444740410025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40062755638585110169598444740410025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40062755638585110169598444740410024999999 rfl
  have hInt7 : (0 : Int) * 40062755638585110169598444740410025000000 < (338114701405108132660407112482374360275401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338114701405108132660407112482374360275400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G036082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082F00LogPositive.lo = N3.frac (2345190215371) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G036082F00LogPositive.hi = N3.frac (2345190215373) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G036082F00LogValue.lo = N3.frac (2345190215371) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G036082F00LogValue.hi = N3.frac (2345190215373) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2345190215371 : Int) * 1099511627776 = (2345190215371 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G036082F00LogPositive.lo = q11EdgeS000G036082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2345190215373 : Int) * 1099511627776 = (2345190215373 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G036082F00LogPositive.hi = q11EdgeS000G036082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G036082F00AtanMagnitude : Rat := ((193778286099234497567 : Rat) / 4275042990000000000)
def q11EdgeS000G036082F00AtanReduced : Rat := ((4275042990000000000 : Rat) / 193778286099234497567)
def q11EdgeS000G036082F00AtanRatio : Rat := ((4275042990000000000 : Rat) / 193778286099234497567)
def q11EdgeS000G036082F00AtanDown : Rat := ((24256894677 : Rat) / 1099511627776)
def q11EdgeS000G036082F00AtanUp : Rat := ((12128447339 : Rat) / 549755813888)
def q11EdgeS000G036082F00AtanIndex : Nat := 0
theorem q11EdgeS000G036082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G036082F00AtanArgument = q11EdgeS000G036082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G036082F00AtanArgument = N3.frac (193778286099234497567) (4275042990000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4275042990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4275042989999999999 rfl
  have hInt5 : (0 : Int) * 4275042990000000000 ≤ (193778286099234497567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193778286099234497567 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G036082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G036082F00AtanMagnitude = N3.frac (193778286099234497567) (4275042990000000000) := rfl
  have hInt8 : (4275042990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4275042990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (193778286099234497567 : Int) * 4275042990000000000 = (193778286099234497567 : Int) * 4275042990000000000 := rfl
  have hBridge11 : q11EdgeS000G036082F00AtanArgument = q11EdgeS000G036082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G036082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G036082F00AtanMagnitude = q11EdgeS000G036082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G036082F00AtanMagnitude = N3.frac (193778286099234497567) (4275042990000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4275042990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4275042989999999999 rfl
  have hInt5 : (1 : Int) * 4275042990000000000 < (193778286099234497567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189503243109234497566 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G036082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4275042990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (193778286099234497567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (193778286099234497567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4275042990000000000 * (193778286099234497567 : Int) = (4275042990000000000 : Int) * 1 * (193778286099234497567 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G036082F00AtanMagnitude) = N3.frac (4275042990000000000) (193778286099234497567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G036082F00AtanReduced = N3.frac (4275042990000000000) (193778286099234497567) := rfl
  have hInt14 : (193778286099234497567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (193778286099234497567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4275042990000000000 : Int) * 193778286099234497567 = (4275042990000000000 : Int) * 193778286099234497567 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G036082F00AtanMagnitude) = q11EdgeS000G036082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G036082F00AtanIndex_exact : atIdx q11EdgeS000G036082F00AtanReduced = q11EdgeS000G036082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G036082F00AtanReduced = N3.frac (4275042990000000000) (193778286099234497567) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (193778286099234497567 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193778286099234497566 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4275042990000000000 : Int) * 8 < (1 : Int) * 193778286099234497567 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159577942179234497566 rfl
  have hBridge13 : q11EdgeS000G036082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G036082F00AtanIndex]
theorem q11EdgeS000G036082F00AtanRatio_exact : (q11EdgeS000G036082F00AtanReduced - (q11EdgeS000G036082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G036082F00AtanReduced * ((q11EdgeS000G036082F00AtanIndex : Rat) / 4)) = q11EdgeS000G036082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G036082F00AtanReduced = N3.frac (4275042990000000000) (193778286099234497567) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G036082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G036082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G036082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G036082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (193778286099234497567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193778286099234497567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4275042990000000000 : Int) * 1 - (0 : Int) * 193778286099234497567) * (193778286099234497567 : Int) = (4275042990000000000 : Int) * 193778286099234497567 * 1 := rfl
  have hBridge16 : (q11EdgeS000G036082F00AtanReduced - ((q11EdgeS000G036082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (4275042990000000000) (193778286099234497567) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (193778286099234497567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4275042990000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 193778286099234497567 * 1 := rfl
  have hBridge22 : (q11EdgeS000G036082F00AtanReduced * ((q11EdgeS000G036082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G036082F00AtanReduced * ((q11EdgeS000G036082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (193778286099234497567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (193778286099234497567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4275042990000000000 : Int) * 1 * (193778286099234497567 : Int) = (4275042990000000000 : Int) * 193778286099234497567 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082F00AtanReduced - ((q11EdgeS000G036082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082F00AtanReduced * ((q11EdgeS000G036082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4275042990000000000) (193778286099234497567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G036082F00AtanRatio = N3.frac (4275042990000000000) (193778286099234497567) := rfl
  have hInt35 : (193778286099234497567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (193778286099234497567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4275042990000000000 : Int) * 193778286099234497567 = (4275042990000000000 : Int) * 193778286099234497567 := rfl
  have hBridge38 : ((q11EdgeS000G036082F00AtanReduced - ((q11EdgeS000G036082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082F00AtanReduced * ((q11EdgeS000G036082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G036082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G036082F00AtanDown_exact : rdn q11EdgeS000G036082F00AtanRatio = q11EdgeS000G036082F00AtanDown := by
  have hBridge1 : q11EdgeS000G036082F00AtanRatio = N3.frac (4275042990000000000) (193778286099234497567) := rfl
  have hInt2 : 0 < (193778286099234497567 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24256894677 : Int) * 193778286099234497567 ≤ (4275042990000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148573712432268249141 rfl
  have hInt4 : (4275042990000000000 : Int) * 1099511627776 < ((24256894677 : Int)+1) * 193778286099234497567 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45204573666966248425 rfl
  have hBridge5 : (rdn q11EdgeS000G036082F00AtanRatio) = N3.frac (24256894677) 1099511627776 := root129_rdn_cert (24256894677 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082F00AtanDown = N3.frac (24256894677) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24256894677 : Int) * 1099511627776 = (24256894677 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G036082F00AtanRatio) = q11EdgeS000G036082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G036082F00AtanUp_exact : rup q11EdgeS000G036082F00AtanRatio = q11EdgeS000G036082F00AtanUp := by
  have hBridge1 : q11EdgeS000G036082F00AtanRatio = N3.frac (4275042990000000000) (193778286099234497567) := rfl
  have hInt2 : 0 < (193778286099234497567 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24256894678 : Int)-1) * 193778286099234497567 < (4275042990000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148573712432268249140 rfl
  have hInt4 : (4275042990000000000 : Int) * 1099511627776 ≤ (24256894678 : Int) * 193778286099234497567 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45204573666966248426 rfl
  have hBridge5 : (rup q11EdgeS000G036082F00AtanRatio) = N3.frac (24256894678) 1099511627776 := root129_rup_cert (24256894678 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082F00AtanUp = N3.frac (12128447339) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24256894678 : Int) * 549755813888 = (12128447339 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G036082F00AtanRatio) = q11EdgeS000G036082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G036082F00AtanH0 : Rat := ((994004959758040501718322566355163385317458545176586647606985250221293738085214884177518576238781089112122854456173150896917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G036082F00AtanH1 : Rat := ((822114942975345657947500861288890065768262815692892236887412316569964832393949768371516793121209801 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G036082F00AtanH2 : Rat := ((135999945015194861273772781338303970270577838931471661573703881442943669157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G036082F00AtanH3 : Rat := ((16070434625736810022018099341663744519963113053911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G036082F00AtanH4 : Rat := ((13292888443306581283358975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G036082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082F00AtanP1 : Rat := ((588396939371070934329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G036082F00AtanP2 : Rat := ((346210958261243724959800876165797030680241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G036082F00AtanP3 : Rat := ((203709468217641393856242863875894638432178023469789906308893289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G036082F00AtanP4 : Rat := ((119862027620168644647890629484072000947972293896484470712645030764616775431187818081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G036082F00AtanP5 : Rat := ((70526450198517999754181962489253475715050548600772498242529361251241568212506613425827289560599549802649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G036082F00AtanP6 : Rat := ((41497547441514249161835180877598058651812696882259789438039830311878629209512370084911096187136777985694028502096731989237521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G036082F00AtanH6_exact : hsum (-q11EdgeS000G036082F00AtanDown ^ 2) 6 0 = q11EdgeS000G036082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G036082F00AtanDown = N3.frac (24256894677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24256894677 : Int) * (24256894677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (588396939371070934329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F00AtanDown ^ 2) = (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) := pow_two q11EdgeS000G036082F00AtanDown
  have hBridge8 : (q11EdgeS000G036082F00AtanDown ^ 2) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F00AtanDown ^ 2)) = N3.frac (-588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G036082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G036082F00AtanH5_exact : hsum (-q11EdgeS000G036082F00AtanDown ^ 2) 5 1 = q11EdgeS000G036082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G036082F00AtanDown = N3.frac (24256894677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24256894677 : Int) * (24256894677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (588396939371070934329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F00AtanDown ^ 2) = (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) := pow_two q11EdgeS000G036082F00AtanDown
  have hBridge8 : (q11EdgeS000G036082F00AtanDown ^ 2) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F00AtanDown ^ 2)) = N3.frac (-588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-588396939371070934329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F00AtanDown ^ 2)) * q11EdgeS000G036082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082F00AtanDown ^ 2)) * q11EdgeS000G036082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082F00AtanDown ^ 2)) * q11EdgeS000G036082F00AtanH6)) = q11EdgeS000G036082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F00AtanDown ^ 2) 5 0 q11EdgeS000G036082F00AtanH6 q11EdgeS000G036082F00AtanH5 q11EdgeS000G036082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_097b6333445696c7 : q11EdgeS000G036082F00AtanH4 = N3.frac (13292888443306581283358975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G036082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F00AtanH4_exact : hsum (-q11EdgeS000G036082F00AtanDown ^ 2) 4 2 = q11EdgeS000G036082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G036082F00AtanDown = N3.frac (24256894677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24256894677 : Int) * (24256894677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (588396939371070934329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F00AtanDown ^ 2) = (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) := pow_two q11EdgeS000G036082F00AtanDown
  have hBridge8 : (q11EdgeS000G036082F00AtanDown ^ 2) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F00AtanDown ^ 2)) = N3.frac (-588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F00AtanH4 = N3.frac (13292888443306581283358975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_097b6333445696c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-588396939371070934329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-588396939371070934329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F00AtanDown ^ 2)) * q11EdgeS000G036082F00AtanH5) = N3.frac (-588396939371070934329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-588396939371070934329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292888443306581283358975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082F00AtanDown ^ 2)) * q11EdgeS000G036082F00AtanH5)) = N3.frac (13292888443306581283358975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292888443306581283358975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292888443306581283358975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082F00AtanDown ^ 2)) * q11EdgeS000G036082F00AtanH5)) = q11EdgeS000G036082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F00AtanDown ^ 2) 4 1 q11EdgeS000G036082F00AtanH5 q11EdgeS000G036082F00AtanH4 q11EdgeS000G036082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ace445408e7373c1 : q11EdgeS000G036082F00AtanH3 = N3.frac (16070434625736810022018099341663744519963113053911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G036082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F00AtanH3_exact : hsum (-q11EdgeS000G036082F00AtanDown ^ 2) 3 3 = q11EdgeS000G036082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G036082F00AtanDown = N3.frac (24256894677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24256894677 : Int) * (24256894677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (588396939371070934329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F00AtanDown ^ 2) = (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) := pow_two q11EdgeS000G036082F00AtanDown
  have hBridge8 : (q11EdgeS000G036082F00AtanDown ^ 2) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F00AtanDown ^ 2)) = N3.frac (-588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F00AtanH3 = N3.frac (16070434625736810022018099341663744519963113053911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ace445408e7373c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F00AtanH4 = N3.frac (13292888443306581283358975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_097b6333445696c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-588396939371070934329 : Int) * (13292888443306581283358975 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-869054986160296888919116887909813750306416975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F00AtanDown ^ 2)) * q11EdgeS000G036082F00AtanH4) = N3.frac (-869054986160296888919116887909813750306416975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-869054986160296888919116887909813750306416975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16070434625736810022018099341663744519963113053911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082F00AtanDown ^ 2)) * q11EdgeS000G036082F00AtanH4)) = N3.frac (16070434625736810022018099341663744519963113053911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16070434625736810022018099341663744519963113053911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16070434625736810022018099341663744519963113053911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082F00AtanDown ^ 2)) * q11EdgeS000G036082F00AtanH4)) = q11EdgeS000G036082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F00AtanDown ^ 2) 3 2 q11EdgeS000G036082F00AtanH4 q11EdgeS000G036082F00AtanH3 q11EdgeS000G036082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a176baea0428f879 : q11EdgeS000G036082F00AtanH2 = N3.frac (135999945015194861273772781338303970270577838931471661573703881442943669157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G036082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F00AtanH2_exact : hsum (-q11EdgeS000G036082F00AtanDown ^ 2) 2 4 = q11EdgeS000G036082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G036082F00AtanDown = N3.frac (24256894677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24256894677 : Int) * (24256894677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (588396939371070934329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F00AtanDown ^ 2) = (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) := pow_two q11EdgeS000G036082F00AtanDown
  have hBridge8 : (q11EdgeS000G036082F00AtanDown ^ 2) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F00AtanDown ^ 2)) = N3.frac (-588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F00AtanH2 = N3.frac (135999945015194861273772781338303970270577838931471661573703881442943669157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a176baea0428f879
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F00AtanH3 = N3.frac (16070434625736810022018099341663744519963113053911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ace445408e7373c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-588396939371070934329 : Int) * (16070434625736810022018099341663744519963113053911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-9455794548146420828225243780151089627684225590199640331959211317610719 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F00AtanDown ^ 2)) * q11EdgeS000G036082F00AtanH3) = N3.frac (-9455794548146420828225243780151089627684225590199640331959211317610719) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-9455794548146420828225243780151089627684225590199640331959211317610719 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135999945015194861273772781338303970270577838931471661573703881442943669157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082F00AtanDown ^ 2)) * q11EdgeS000G036082F00AtanH3)) = N3.frac (135999945015194861273772781338303970270577838931471661573703881442943669157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135999945015194861273772781338303970270577838931471661573703881442943669157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135999945015194861273772781338303970270577838931471661573703881442943669157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082F00AtanDown ^ 2)) * q11EdgeS000G036082F00AtanH3)) = q11EdgeS000G036082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F00AtanDown ^ 2) 2 3 q11EdgeS000G036082F00AtanH3 q11EdgeS000G036082F00AtanH2 q11EdgeS000G036082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6948692c5fc547ae : q11EdgeS000G036082F00AtanH1 = N3.frac (822114942975345657947500861288890065768262815692892236887412316569964832393949768371516793121209801) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G036082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F00AtanH1_exact : hsum (-q11EdgeS000G036082F00AtanDown ^ 2) 1 5 = q11EdgeS000G036082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G036082F00AtanDown = N3.frac (24256894677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24256894677 : Int) * (24256894677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (588396939371070934329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F00AtanDown ^ 2) = (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) := pow_two q11EdgeS000G036082F00AtanDown
  have hBridge8 : (q11EdgeS000G036082F00AtanDown ^ 2) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F00AtanDown ^ 2)) = N3.frac (-588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F00AtanH1 = N3.frac (822114942975345657947500861288890065768262815692892236887412316569964832393949768371516793121209801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6948692c5fc547ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F00AtanH2 = N3.frac (135999945015194861273772781338303970270577838931471661573703881442943669157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a176baea0428f879
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-588396939371070934329 : Int) * (135999945015194861273772781338303970270577838931471661573703881442943669157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-80021951401574591527498528795832784592808471473026514066234147196587343865614462441203449790653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F00AtanDown ^ 2)) * q11EdgeS000G036082F00AtanH2) = N3.frac (-80021951401574591527498528795832784592808471473026514066234147196587343865614462441203449790653) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-80021951401574591527498528795832784592808471473026514066234147196587343865614462441203449790653 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822114942975345657947500861288890065768262815692892236887412316569964832393949768371516793121209801 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082F00AtanDown ^ 2)) * q11EdgeS000G036082F00AtanH2)) = N3.frac (822114942975345657947500861288890065768262815692892236887412316569964832393949768371516793121209801) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822114942975345657947500861288890065768262815692892236887412316569964832393949768371516793121209801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822114942975345657947500861288890065768262815692892236887412316569964832393949768371516793121209801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082F00AtanDown ^ 2)) * q11EdgeS000G036082F00AtanH2)) = q11EdgeS000G036082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F00AtanDown ^ 2) 1 4 q11EdgeS000G036082F00AtanH2 q11EdgeS000G036082F00AtanH1 q11EdgeS000G036082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e259e07f533771c2 : q11EdgeS000G036082F00AtanH0 = N3.frac (994004959758040501718322566355163385317458545176586647606985250221293738085214884177518576238781089112122854456173150896917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G036082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F00AtanH0_exact : hsum (-q11EdgeS000G036082F00AtanDown ^ 2) 0 6 = q11EdgeS000G036082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G036082F00AtanDown = N3.frac (24256894677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24256894677 : Int) * (24256894677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (588396939371070934329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F00AtanDown ^ 2) = (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) := pow_two q11EdgeS000G036082F00AtanDown
  have hBridge8 : (q11EdgeS000G036082F00AtanDown ^ 2) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F00AtanDown ^ 2)) = N3.frac (-588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F00AtanH0 = N3.frac (994004959758040501718322566355163385317458545176586647606985250221293738085214884177518576238781089112122854456173150896917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e259e07f533771c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F00AtanH1 = N3.frac (822114942975345657947500861288890065768262815692892236887412316569964832393949768371516793121209801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6948692c5fc547ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-588396939371070934329 : Int) * (822114942975345657947500861288890065768262815692892236887412316569964832393949768371516793121209801 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-161243305419305299206314865996186299478185062664404832818602046855596391268975754894884774071975990699866753334634052843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F00AtanDown ^ 2)) * q11EdgeS000G036082F00AtanH1) = N3.frac (-161243305419305299206314865996186299478185062664404832818602046855596391268975754894884774071975990699866753334634052843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-161243305419305299206314865996186299478185062664404832818602046855596391268975754894884774071975990699866753334634052843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994004959758040501718322566355163385317458545176586647606985250221293738085214884177518576238781089112122854456173150896917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082F00AtanDown ^ 2)) * q11EdgeS000G036082F00AtanH1)) = N3.frac (994004959758040501718322566355163385317458545176586647606985250221293738085214884177518576238781089112122854456173150896917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994004959758040501718322566355163385317458545176586647606985250221293738085214884177518576238781089112122854456173150896917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994004959758040501718322566355163385317458545176586647606985250221293738085214884177518576238781089112122854456173150896917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082F00AtanDown ^ 2)) * q11EdgeS000G036082F00AtanH1)) = q11EdgeS000G036082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F00AtanDown ^ 2) 0 5 q11EdgeS000G036082F00AtanH1 q11EdgeS000G036082F00AtanH0 q11EdgeS000G036082F00AtanH1_exact hBridge33
theorem q11EdgeS000G036082F00AtanP0_exact : (q11EdgeS000G036082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G036082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G036082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9c954f07d53ad887 : q11EdgeS000G036082F00AtanP1 = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G036082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F00AtanP1_exact : (q11EdgeS000G036082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G036082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G036082F00AtanP1 = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9c954f07d53ad887
  have hBridge2 : q11EdgeS000G036082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082F00AtanDown = N3.frac (24256894677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24256894677 : Int) * (24256894677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (588396939371070934329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F00AtanDown ^ 2) = (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) := pow_two q11EdgeS000G036082F00AtanDown
  have hBridge10 : (q11EdgeS000G036082F00AtanDown ^ 2) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (588396939371070934329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (588396939371070934329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F00AtanP0 * (q11EdgeS000G036082F00AtanDown ^ 2)) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (588396939371070934329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (588396939371070934329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F00AtanP0 * (q11EdgeS000G036082F00AtanDown ^ 2)) = q11EdgeS000G036082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F00AtanDown ^ 2) 0 q11EdgeS000G036082F00AtanP0 q11EdgeS000G036082F00AtanP1 q11EdgeS000G036082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8fc07c909eff4adc : q11EdgeS000G036082F00AtanP2 = N3.frac (346210958261243724959800876165797030680241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G036082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F00AtanP2_exact : (q11EdgeS000G036082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G036082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G036082F00AtanP2 = N3.frac (346210958261243724959800876165797030680241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8fc07c909eff4adc
  have hBridge2 : q11EdgeS000G036082F00AtanP1 = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9c954f07d53ad887
  have hBridge3 : q11EdgeS000G036082F00AtanDown = N3.frac (24256894677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24256894677 : Int) * (24256894677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (588396939371070934329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F00AtanDown ^ 2) = (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) := pow_two q11EdgeS000G036082F00AtanDown
  have hBridge10 : (q11EdgeS000G036082F00AtanDown ^ 2) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (588396939371070934329 : Int) * (588396939371070934329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (346210958261243724959800876165797030680241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F00AtanP1 * (q11EdgeS000G036082F00AtanDown ^ 2)) = N3.frac (346210958261243724959800876165797030680241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (346210958261243724959800876165797030680241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (346210958261243724959800876165797030680241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F00AtanP1 * (q11EdgeS000G036082F00AtanDown ^ 2)) = q11EdgeS000G036082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F00AtanDown ^ 2) 1 q11EdgeS000G036082F00AtanP1 q11EdgeS000G036082F00AtanP2 q11EdgeS000G036082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_94c04a6d42913c7b : q11EdgeS000G036082F00AtanP3 = N3.frac (203709468217641393856242863875894638432178023469789906308893289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G036082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F00AtanP3_exact : (q11EdgeS000G036082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G036082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G036082F00AtanP3 = N3.frac (203709468217641393856242863875894638432178023469789906308893289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_94c04a6d42913c7b
  have hBridge2 : q11EdgeS000G036082F00AtanP2 = N3.frac (346210958261243724959800876165797030680241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8fc07c909eff4adc
  have hBridge3 : q11EdgeS000G036082F00AtanDown = N3.frac (24256894677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24256894677 : Int) * (24256894677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (588396939371070934329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F00AtanDown ^ 2) = (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) := pow_two q11EdgeS000G036082F00AtanDown
  have hBridge10 : (q11EdgeS000G036082F00AtanDown ^ 2) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (346210958261243724959800876165797030680241 : Int) * (588396939371070934329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (203709468217641393856242863875894638432178023469789906308893289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F00AtanP2 * (q11EdgeS000G036082F00AtanDown ^ 2)) = N3.frac (203709468217641393856242863875894638432178023469789906308893289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (203709468217641393856242863875894638432178023469789906308893289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (203709468217641393856242863875894638432178023469789906308893289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F00AtanP2 * (q11EdgeS000G036082F00AtanDown ^ 2)) = q11EdgeS000G036082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F00AtanDown ^ 2) 2 q11EdgeS000G036082F00AtanP2 q11EdgeS000G036082F00AtanP3 q11EdgeS000G036082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_87bd86c35e2296ed : q11EdgeS000G036082F00AtanP4 = N3.frac (119862027620168644647890629484072000947972293896484470712645030764616775431187818081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G036082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F00AtanP4_exact : (q11EdgeS000G036082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G036082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G036082F00AtanP4 = N3.frac (119862027620168644647890629484072000947972293896484470712645030764616775431187818081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87bd86c35e2296ed
  have hBridge2 : q11EdgeS000G036082F00AtanP3 = N3.frac (203709468217641393856242863875894638432178023469789906308893289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_94c04a6d42913c7b
  have hBridge3 : q11EdgeS000G036082F00AtanDown = N3.frac (24256894677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24256894677 : Int) * (24256894677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (588396939371070934329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F00AtanDown ^ 2) = (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) := pow_two q11EdgeS000G036082F00AtanDown
  have hBridge10 : (q11EdgeS000G036082F00AtanDown ^ 2) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (203709468217641393856242863875894638432178023469789906308893289 : Int) * (588396939371070934329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (119862027620168644647890629484072000947972293896484470712645030764616775431187818081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F00AtanP3 * (q11EdgeS000G036082F00AtanDown ^ 2)) = N3.frac (119862027620168644647890629484072000947972293896484470712645030764616775431187818081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119862027620168644647890629484072000947972293896484470712645030764616775431187818081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (119862027620168644647890629484072000947972293896484470712645030764616775431187818081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F00AtanP3 * (q11EdgeS000G036082F00AtanDown ^ 2)) = q11EdgeS000G036082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F00AtanDown ^ 2) 3 q11EdgeS000G036082F00AtanP3 q11EdgeS000G036082F00AtanP4 q11EdgeS000G036082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d2693766d7730bb5 : q11EdgeS000G036082F00AtanP5 = N3.frac (70526450198517999754181962489253475715050548600772498242529361251241568212506613425827289560599549802649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G036082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F00AtanP5_exact : (q11EdgeS000G036082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G036082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G036082F00AtanP5 = N3.frac (70526450198517999754181962489253475715050548600772498242529361251241568212506613425827289560599549802649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d2693766d7730bb5
  have hBridge2 : q11EdgeS000G036082F00AtanP4 = N3.frac (119862027620168644647890629484072000947972293896484470712645030764616775431187818081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87bd86c35e2296ed
  have hBridge3 : q11EdgeS000G036082F00AtanDown = N3.frac (24256894677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24256894677 : Int) * (24256894677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (588396939371070934329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F00AtanDown ^ 2) = (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) := pow_two q11EdgeS000G036082F00AtanDown
  have hBridge10 : (q11EdgeS000G036082F00AtanDown ^ 2) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119862027620168644647890629484072000947972293896484470712645030764616775431187818081 : Int) * (588396939371070934329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (70526450198517999754181962489253475715050548600772498242529361251241568212506613425827289560599549802649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F00AtanP4 * (q11EdgeS000G036082F00AtanDown ^ 2)) = N3.frac (70526450198517999754181962489253475715050548600772498242529361251241568212506613425827289560599549802649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70526450198517999754181962489253475715050548600772498242529361251241568212506613425827289560599549802649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (70526450198517999754181962489253475715050548600772498242529361251241568212506613425827289560599549802649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F00AtanP4 * (q11EdgeS000G036082F00AtanDown ^ 2)) = q11EdgeS000G036082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F00AtanDown ^ 2) 4 q11EdgeS000G036082F00AtanP4 q11EdgeS000G036082F00AtanP5 q11EdgeS000G036082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_18d223d3508721fc : q11EdgeS000G036082F00AtanP6 = N3.frac (41497547441514249161835180877598058651812696882259789438039830311878629209512370084911096187136777985694028502096731989237521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G036082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F00AtanP6_exact : (q11EdgeS000G036082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G036082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G036082F00AtanP6 = N3.frac (41497547441514249161835180877598058651812696882259789438039830311878629209512370084911096187136777985694028502096731989237521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_18d223d3508721fc
  have hBridge2 : q11EdgeS000G036082F00AtanP5 = N3.frac (70526450198517999754181962489253475715050548600772498242529361251241568212506613425827289560599549802649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d2693766d7730bb5
  have hBridge3 : q11EdgeS000G036082F00AtanDown = N3.frac (24256894677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24256894677 : Int) * (24256894677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (588396939371070934329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F00AtanDown ^ 2) = (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanDown) := pow_two q11EdgeS000G036082F00AtanDown
  have hBridge10 : (q11EdgeS000G036082F00AtanDown ^ 2) = N3.frac (588396939371070934329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70526450198517999754181962489253475715050548600772498242529361251241568212506613425827289560599549802649 : Int) * (588396939371070934329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (41497547441514249161835180877598058651812696882259789438039830311878629209512370084911096187136777985694028502096731989237521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F00AtanP5 * (q11EdgeS000G036082F00AtanDown ^ 2)) = N3.frac (41497547441514249161835180877598058651812696882259789438039830311878629209512370084911096187136777985694028502096731989237521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41497547441514249161835180877598058651812696882259789438039830311878629209512370084911096187136777985694028502096731989237521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (41497547441514249161835180877598058651812696882259789438039830311878629209512370084911096187136777985694028502096731989237521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F00AtanP5 * (q11EdgeS000G036082F00AtanDown ^ 2)) = q11EdgeS000G036082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F00AtanDown ^ 2) 5 q11EdgeS000G036082F00AtanP5 q11EdgeS000G036082F00AtanP6 q11EdgeS000G036082F00AtanP5_exact hBridge19
def q11EdgeS000G036082F00AtanSeries : QI := ⟨((378936779063313960088434539067703447132096707743837104781842958485981395801873025117378402237859433105432672608529122021078555901399955904604575899376125081947 : Rat) / (5005 * 2 ^ 520)), ((378936779078938311583541163446753160175882801167256316699722789782652788911054072139700096984033118693577767109666450502801122490826534329056613825547960714917 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G036082F00AtanShifted : QI := ⟨((378936779063313960088434539067703447132096707743837104781842958485981395801873025117378402237859433105432672608529122021078555901399955904604575899376125081947 : Rat) / (5005 * 2 ^ 520)), ((378936779078938311583541163446753160175882801167256316699722789782652788911054072139700096984033118693577767109666450502801122490826534329056613825547960714917 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G036082F00AtanPositive : QI := ⟨((507469531824136300583270359141678496640839945925626821249516566174161247572293367495218732684023693352768657453300158201255363879482696549679402083571857431767220882692437423 : Rat) / (95462799072265625 * 2 ^ 520)), ((507469531824434311439536426743863440166201905901287624940407138540679544806718516860746473235560956401709861944055502183968605202681253118981799369052705556055299811239201361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G036082F00AtanValue : QI := ⟨((851427932857 : Rat) / 549755813888), ((425713966429 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_438af49110a5231c : q11EdgeS000G036082F00AtanSeries.lo = N3.frac (378936779063313960088434539067703447132096707743837104781842958485981395801873025117378402237859433105432672608529122021078555901399955904604575899376125081947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b745c028829d657 : q11EdgeS000G036082F00AtanSeries.hi = N3.frac (378936779078938311583541163446753160175882801167256316699722789782652788911054072139700096984033118693577767109666450502801122490826534329056613825547960714917) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F00AtanSeries_exact : atser q11EdgeS000G036082F00AtanRatio = q11EdgeS000G036082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G036082F00AtanRatio q11EdgeS000G036082F00AtanDown q11EdgeS000G036082F00AtanUp q11EdgeS000G036082F00AtanH0 q11EdgeS000G036082F00AtanP6 q11EdgeS000G036082F00AtanSeries
    q11EdgeS000G036082F00AtanDown_exact q11EdgeS000G036082F00AtanUp_exact q11EdgeS000G036082F00AtanH0_exact q11EdgeS000G036082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F00AtanDown = N3.frac (24256894677) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G036082F00AtanUp = N3.frac (12128447339) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G036082F00AtanH0 = N3.frac (994004959758040501718322566355163385317458545176586647606985250221293738085214884177518576238781089112122854456173150896917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e259e07f533771c2
  have hBridge7 : q11EdgeS000G036082F00AtanP6 = N3.frac (41497547441514249161835180877598058651812696882259789438039830311878629209512370084911096187136777985694028502096731989237521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_18d223d3508721fc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24256894677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24256894677 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G036082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (24256894677 : Int) * (994004959758040501718322566355163385317458545176586647606985250221293738085214884177518576238781089112122854456173150896917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (24111473617266411854081588013189542012772360139662108677367155304110413147412681096406821875035107681452115524427992233781743753010809 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanH0) = N3.frac (24111473617266411854081588013189542012772360139662108677367155304110413147412681096406821875035107681452115524427992233781743753010809) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24256894677 : Int) * (41497547441514249161835180877598058651812696882259789438039830311878629209512370084911096187136777985694028502096731989237521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1006601637642621959313371510581140537456689203404301982150729181206191970742277327678334007119993105792112262123196501528831244433575717 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanP6) = N3.frac (1006601637642621959313371510581140537456689203404301982150729181206191970742277327678334007119993105792112262123196501528831244433575717) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1006601637642621959313371510581140537456689203404301982150729181206191970742277327678334007119993105792112262123196501528831244433575717 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1006601637642621959313371510581140537456689203404301982150729181206191970742277327678334007119993105792112262123196501528831244433575717 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanP6) / (13 : Rat)) = N3.frac (1006601637642621959313371510581140537456689203404301982150729181206191970742277327678334007119993105792112262123196501528831244433575717) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((24111473617266411854081588013189542012772360139662108677367155304110413147412681096406821875035107681452115524427992233781743753010809 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1006601637642621959313371510581140537456689203404301982150729181206191970742277327678334007119993105792112262123196501528831244433575717 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (378936779063313960088434539067703447132096707743837104781842958485981395801873025117378402237859433105432672608529122021078555901399955904604575899376125081947 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanH0) - ((q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanP6) / (13 : Rat))) = N3.frac (378936779063313960088434539067703447132096707743837104781842958485981395801873025117378402237859433105432672608529122021078555901399955904604575899376125081947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((24111473617266411854081588013189542012772360139662108677367155304110413147412681096406821875035107681452115524427992233781743753010809 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1006601637642621959313371510581140537456689203404301982150729181206191970742277327678334007119993105792112262123196501528831244433575717 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (378936779063313960089209622328688266040768003806984582995684609172602708328129086586907170055330986647744989794011516712538482343234817210781775957589978384037 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanH0) + ((q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanP6) / (13 : Rat))) = N3.frac (378936779063313960089209622328688266040768003806984582995684609172602708328129086586907170055330986647744989794011516712538482343234817210781775957589978384037) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12128447339 : Int) * 1099511627776 - (24256894677 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G036082F00AtanUp - q11EdgeS000G036082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((378936779063313960089209622328688266040768003806984582995684609172602708328129086586907170055330986647744989794011516712538482343234817210781775957589978384037 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (378936779078938311583541163446753160175882801167256316699722789782652788911054072139700096984033118693577767109666450502801122490826534329056613825547960714917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanH0) + ((q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G036082F00AtanUp - q11EdgeS000G036082F00AtanDown)) = N3.frac (378936779078938311583541163446753160175882801167256316699722789782652788911054072139700096984033118693577767109666450502801122490826534329056613825547960714917) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G036082F00AtanSeries.lo = N3.frac (378936779063313960088434539067703447132096707743837104781842958485981395801873025117378402237859433105432672608529122021078555901399955904604575899376125081947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_438af49110a5231c
  have hBridge52 : q11EdgeS000G036082F00AtanSeries.hi = N3.frac (378936779078938311583541163446753160175882801167256316699722789782652788911054072139700096984033118693577767109666450502801122490826534329056613825547960714917) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b745c028829d657
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (378936779063313960088434539067703447132096707743837104781842958485981395801873025117378402237859433105432672608529122021078555901399955904604575899376125081947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (378936779063313960088434539067703447132096707743837104781842958485981395801873025117378402237859433105432672608529122021078555901399955904604575899376125081947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanH0) - ((q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanP6) / (13 : Rat))) = q11EdgeS000G036082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (378936779078938311583541163446753160175882801167256316699722789782652788911054072139700096984033118693577767109666450502801122490826534329056613825547960714917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (378936779078938311583541163446753160175882801167256316699722789782652788911054072139700096984033118693577767109666450502801122490826534329056613825547960714917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanH0) + ((q11EdgeS000G036082F00AtanDown * q11EdgeS000G036082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G036082F00AtanUp - q11EdgeS000G036082F00AtanDown)) = q11EdgeS000G036082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9d9280b460f95f65 : q11EdgeS000G036082F00AtanShifted.lo = N3.frac (378936779063313960088434539067703447132096707743837104781842958485981395801873025117378402237859433105432672608529122021078555901399955904604575899376125081947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56a739ea88c74a55 : q11EdgeS000G036082F00AtanShifted.hi = N3.frac (378936779078938311583541163446753160175882801167256316699722789782652788911054072139700096984033118693577767109666450502801122490826534329056613825547960714917) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F00AtanShifted_exact : atanS q11EdgeS000G036082F00AtanReduced = q11EdgeS000G036082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G036082F00AtanReduced q11EdgeS000G036082F00AtanRatio q11EdgeS000G036082F00AtanIndex q11EdgeS000G036082F00AtanSeries q11EdgeS000G036082F00AtanShifted
    q11EdgeS000G036082F00AtanIndex_exact q11EdgeS000G036082F00AtanRatio_exact q11EdgeS000G036082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F00AtanSeries.lo = N3.frac (378936779063313960088434539067703447132096707743837104781842958485981395801873025117378402237859433105432672608529122021078555901399955904604575899376125081947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_438af49110a5231c
  have hBridge5 : q11EdgeS000G036082F00AtanSeries.hi = N3.frac (378936779078938311583541163446753160175882801167256316699722789782652788911054072139700096984033118693577767109666450502801122490826534329056613825547960714917) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b745c028829d657
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (378936779063313960088434539067703447132096707743837104781842958485981395801873025117378402237859433105432672608529122021078555901399955904604575899376125081947 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (378936779063313960088434539067703447132096707743837104781842958485981395801873025117378402237859433105432672608529122021078555901399955904604575899376125081947 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G036082F00AtanSeries.lo) = N3.frac (378936779063313960088434539067703447132096707743837104781842958485981395801873025117378402237859433105432672608529122021078555901399955904604575899376125081947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (378936779078938311583541163446753160175882801167256316699722789782652788911054072139700096984033118693577767109666450502801122490826534329056613825547960714917 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (378936779078938311583541163446753160175882801167256316699722789782652788911054072139700096984033118693577767109666450502801122490826534329056613825547960714917 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G036082F00AtanSeries.hi) = N3.frac (378936779078938311583541163446753160175882801167256316699722789782652788911054072139700096984033118693577767109666450502801122490826534329056613825547960714917) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G036082F00AtanShifted.lo = N3.frac (378936779063313960088434539067703447132096707743837104781842958485981395801873025117378402237859433105432672608529122021078555901399955904604575899376125081947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d9280b460f95f65
  have hBridge17 : q11EdgeS000G036082F00AtanShifted.hi = N3.frac (378936779078938311583541163446753160175882801167256316699722789782652788911054072139700096984033118693577767109666450502801122490826534329056613825547960714917) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56a739ea88c74a55
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (378936779063313960088434539067703447132096707743837104781842958485981395801873025117378402237859433105432672608529122021078555901399955904604575899376125081947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (378936779063313960088434539067703447132096707743837104781842958485981395801873025117378402237859433105432672608529122021078555901399955904604575899376125081947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G036082F00AtanSeries.lo) = q11EdgeS000G036082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (378936779078938311583541163446753160175882801167256316699722789782652788911054072139700096984033118693577767109666450502801122490826534329056613825547960714917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (378936779078938311583541163446753160175882801167256316699722789782652788911054072139700096984033118693577767109666450502801122490826534329056613825547960714917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G036082F00AtanSeries.hi) = q11EdgeS000G036082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G036082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_63a87383a3538156 : q11EdgeS000G036082F00AtanPositive.lo = N3.frac (507469531824136300583270359141678496640839945925626821249516566174161247572293367495218732684023693352768657453300158201255363879482696549679402083571857431767220882692437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7db3886d85a7a869 : q11EdgeS000G036082F00AtanPositive.hi = N3.frac (507469531824434311439536426743863440166201905901287624940407138540679544806718516860746473235560956401709861944055502183968605202681253118981799369052705556055299811239201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F00AtanPositive_exact : atanP q11EdgeS000G036082F00AtanMagnitude = q11EdgeS000G036082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G036082F00AtanMagnitude q11EdgeS000G036082F00AtanReduced q11EdgeS000G036082F00AtanShifted q11EdgeS000G036082F00AtanPositive
    q11EdgeS000G036082F00AtanReduced_exact q11EdgeS000G036082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F00AtanMagnitude = N3.frac (193778286099234497567) (4275042990000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4275042990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4275042989999999999 rfl
  have hInt7 : (1 : Int) * 4275042990000000000 < (193778286099234497567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189503243109234497566 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G036082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G036082F00AtanShifted.lo = N3.frac (378936779063313960088434539067703447132096707743837104781842958485981395801873025117378402237859433105432672608529122021078555901399955904604575899376125081947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d9280b460f95f65
  have hBridge24 : q11EdgeS000G036082F00AtanShifted.hi = N3.frac (378936779078938311583541163446753160175882801167256316699722789782652788911054072139700096984033118693577767109666450502801122490826534329056613825547960714917) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56a739ea88c74a55
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (378936779078938311583541163446753160175882801167256316699722789782652788911054072139700096984033118693577767109666450502801122490826534329056613825547960714917 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507469531824136300583270359141678496640839945925626821249516566174161247572293367495218732684023693352768657453300158201255363879482696549679402083571857431767220882692437423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082F00AtanShifted.hi) = N3.frac (507469531824136300583270359141678496640839945925626821249516566174161247572293367495218732684023693352768657453300158201255363879482696549679402083571857431767220882692437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (378936779063313960088434539067703447132096707743837104781842958485981395801873025117378402237859433105432672608529122021078555901399955904604575899376125081947 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507469531824434311439536426743863440166201905901287624940407138540679544806718516860746473235560956401709861944055502183968605202681253118981799369052705556055299811239201361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082F00AtanShifted.lo) = N3.frac (507469531824434311439536426743863440166201905901287624940407138540679544806718516860746473235560956401709861944055502183968605202681253118981799369052705556055299811239201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G036082F00AtanPositive.lo = N3.frac (507469531824136300583270359141678496640839945925626821249516566174161247572293367495218732684023693352768657453300158201255363879482696549679402083571857431767220882692437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63a87383a3538156
  have hBridge46 : q11EdgeS000G036082F00AtanPositive.hi = N3.frac (507469531824434311439536426743863440166201905901287624940407138540679544806718516860746473235560956401709861944055502183968605202681253118981799369052705556055299811239201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7db3886d85a7a869
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (507469531824136300583270359141678496640839945925626821249516566174161247572293367495218732684023693352768657453300158201255363879482696549679402083571857431767220882692437423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507469531824136300583270359141678496640839945925626821249516566174161247572293367495218732684023693352768657453300158201255363879482696549679402083571857431767220882692437423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082F00AtanShifted.hi) = q11EdgeS000G036082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (507469531824434311439536426743863440166201905901287624940407138540679544806718516860746473235560956401709861944055502183968605202681253118981799369052705556055299811239201361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507469531824434311439536426743863440166201905901287624940407138540679544806718516860746473235560956401709861944055502183968605202681253118981799369052705556055299811239201361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082F00AtanShifted.lo) = q11EdgeS000G036082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G036082F00AtanValue_exact : atanI q11EdgeS000G036082F00AtanArgument = q11EdgeS000G036082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G036082F00AtanArgument q11EdgeS000G036082F00AtanMagnitude q11EdgeS000G036082F00AtanPositive q11EdgeS000G036082F00AtanValue
    q11EdgeS000G036082F00AtanMagnitude_exact q11EdgeS000G036082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F00AtanArgument = N3.frac (193778286099234497567) (4275042990000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4275042990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4275042989999999999 rfl
  have hInt7 : (0 : Int) * 4275042990000000000 ≤ (193778286099234497567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193778286099234497567 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G036082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082F00AtanPositive.lo = N3.frac (507469531824136300583270359141678496640839945925626821249516566174161247572293367495218732684023693352768657453300158201255363879482696549679402083571857431767220882692437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63a87383a3538156
  have hBridge10 : q11EdgeS000G036082F00AtanPositive.hi = N3.frac (507469531824434311439536426743863440166201905901287624940407138540679544806718516860746473235560956401709861944055502183968605202681253118981799369052705556055299811239201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7db3886d85a7a869
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1702855865714 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (507469531824136300583270359141678496640839945925626821249516566174161247572293367495218732684023693352768657453300158201255363879482696549679402083571857431767220882692437423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31693454588923734593404015446627399958959709022281262949773908820352197875448892359190189222376265734819777734110842379148366483321782938772773961828038648901416527748661248 rfl
  have hInt13 : (507469531824136300583270359141678496640839945925626821249516566174161247572293367495218732684023693352768657453300158201255363879482696549679402083571857431767220882692437423 : Int) * 1099511627776 < ((1702855865714 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 295972945261480066594916273205815275177926159786629522477503557126070795144659030584625147019446740395983979347057920728874280896921344905865411649868498951098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G036082F00AtanPositive.lo) = N3.frac (1702855865714) 1099511627776 := root129_rdn_cert (1702855865714 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1702855865716 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (507469531824434311439536426743863440166201905901287624940407138540679544806718516860746473235560956401709861944055502183968605202681253118981799369052705556055299811239201361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31693456406543492037908196563545277250645447624852443325353916784524247378680604519514967041793762552505426856784851570278763470375647232225680359153524927319828135344603135 rfl
  have hInt17 : (507469531824434311439536426743863440166201905901287624940407138540679544806718516860746473235560956401709861944055502183968605202681253118981799369052705556055299811239201361 : Int) * 1099511627776 ≤ (1702855865716 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 295972943443860309150412092088897397886240421184058342101923549161898745641427318424300369200029243578298330224383911537743883909867480612412505252543012672680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G036082F00AtanPositive.hi) = N3.frac (1702855865716) 1099511627776 := root129_rup_cert (1702855865716 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G036082F00AtanValue.lo = N3.frac (851427932857) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G036082F00AtanValue.hi = N3.frac (425713966429) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702855865714 : Int) * 549755813888 = (851427932857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G036082F00AtanPositive.lo) = q11EdgeS000G036082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702855865716 : Int) * 274877906944 = (425713966429 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G036082F00AtanPositive.hi) = q11EdgeS000G036082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G036082F00 : EV := ⟨⟨((321374600609 : Rat) / 1099511627776), ((321374600613 : Rat) / 1099511627776)⟩, ⟨((2345190215371 : Rat) / 2199023255552), ((2345190215373 : Rat) / 2199023255552)⟩, ⟨((851427932857 : Rat) / 549755813888), ((425713966429 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G036082F00AtU_exact : edge q11EdgeS000G036082F00U q11EdgeS000G036082Y = q11EdgeS000G036082F00 := by
  refine q11Edge082_exact q11EdgeS000G036082F00U q11EdgeS000G036082Y q11EdgeS000G036082F00LogArgument q11EdgeS000G036082F00AtanArgument q11EdgeS000G036082F00LogValue q11EdgeS000G036082F00AtanValue q11EdgeS000G036082F00
    q11EdgeS000G036082F00LogArgument_exact q11EdgeS000G036082F00AtanArgument_exact q11EdgeS000G036082F00LogValue_exact q11EdgeS000G036082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F00U = N3.frac (581334858297703492701) (200156827609215245000) := rfl
  have hBridge5 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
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
  have hInt17 : 0 < (200156827609215245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200156827609215244999 rfl
  have hInt18 : (0 : Int) * 200156827609215245000 ≤ (581334858297703492701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581334858297703492701 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G036082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40031365521843049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40031365521843048 rfl
  have hInt22 : (0 : Int) * 40031365521843049 ≤ (2565025794000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2565025794000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G036082F00LogValue.lo = N3.frac (2345190215371) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G036082F00LogValue.hi = N3.frac (2345190215373) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2345190215371 : Int) * (2199023255552 : Int) = (2345190215371 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F00LogValue.lo) = N3.frac (2345190215371) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2345190215373 : Int) * (2199023255552 : Int) = (2345190215373 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F00LogValue.hi) = N3.frac (2345190215373) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G036082F00AtanValue.lo = N3.frac (851427932857) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G036082F00AtanValue.hi = N3.frac (425713966429) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2345190215371 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146166959819 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F00LogValue.lo) - (1 : Rat)) = N3.frac (146166959819) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (581334858297703492701 : Int) * (146166959819 : Int) * (440149518670176944895809290240000 : Int) = (84971948874184485157603026781119 : Int) * 200156827609215245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F00LogValue.lo) - (1 : Rat))) = N3.frac (84971948874184485157603026781119) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171933405730537869099925504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2565025794000000 : Int) * (851427932857 : Int) * (171933405730537869099925504 : Int) = (17061989136799258698890625 : Int) * 40031365521843049 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G036082Y * q11EdgeS000G036082F00AtanValue.lo) = N3.frac (17061989136799258698890625) (171933405730537869099925504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171933405730537869099925504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((84971948874184485157603026781119 : Int) * 171933405730537869099925504 + (17061989136799258698890625 : Int) * 440149518670176944895809290240000) * (440149518670176944895809290240000 : Int) = (128650641064390587426763026781119 : Int) * 440149518670176944895809290240000 * 171933405730537869099925504 := rfl
  have hBridge57 : ((q11EdgeS000G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F00AtanValue.lo)) = N3.frac (128650641064390587426763026781119) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2345190215373 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146166959821 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F00LogValue.hi) - (1 : Rat)) = N3.frac (146166959821) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (581334858297703492701 : Int) * (146166959821 : Int) * (440149518670176944895809290240000 : Int) = (84971948875347154874198433766521 : Int) * 200156827609215245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F00LogValue.hi) - (1 : Rat))) = N3.frac (84971948875347154874198433766521) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85966702865268934549962752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2565025794000000 : Int) * (425713966429 : Int) * (85966702865268934549962752 : Int) = (8530994568409648981453125 : Int) * 40031365521843049 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G036082Y * q11EdgeS000G036082F00AtanValue.hi) = N3.frac (8530994568409648981453125) (85966702865268934549962752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85966702865268934549962752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((84971948875347154874198433766521 : Int) * 85966702865268934549962752 + (8530994568409648981453125 : Int) * 440149518670176944895809290240000) * (440149518670176944895809290240000 : Int) = (128650641065604557659238433766521 : Int) * 440149518670176944895809290240000 * 85966702865268934549962752 := rfl
  have hBridge77 : ((q11EdgeS000G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F00AtanValue.hi)) = N3.frac (128650641065604557659238433766521) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (440149518670176944895809290240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (321374600609 : Int) * 440149518670176944895809290240000 ≤ (128650641064390587426763026781119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 262299545802542994009071596601344 rfl
  have hInt80 : (128650641064390587426763026781119 : Int) * 1099511627776 < ((321374600609 : Int)+1) * 440149518670176944895809290240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177849972867633950886737693638655 rfl
  have hBridge81 : (rdn ((q11EdgeS000G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F00AtanValue.lo))) = N3.frac (321374600609) 1099511627776 := root129_rdn_cert (321374600609 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440149518670176944895809290240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((321374600613 : Int)-1) * 440149518670176944895809290240000 < (128650641065604557659238433766521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276625376172656031729077815607295 rfl
  have hInt84 : (128650641065604557659238433766521 : Int) * 1099511627776 ≤ (321374600613 : Int) * 440149518670176944895809290240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163524142497520913166731474632704 rfl
  have hBridge85 : (rup ((q11EdgeS000G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F00AtanValue.hi))) = N3.frac (321374600613) 1099511627776 := root129_rup_cert (321374600613 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G036082F00.g.lo = N3.frac (321374600609) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (321374600609 : Int) * 1099511627776 = (321374600609 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F00AtanValue.lo))) = q11EdgeS000G036082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G036082F00.g.hi = N3.frac (321374600613) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (321374600613 : Int) * 1099511627776 = (321374600613 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F00AtanValue.hi))) = q11EdgeS000G036082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G036082F00.l.lo = N3.frac (2345190215371) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2345190215371 : Int) * 2199023255552 = (2345190215371 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F00LogValue.lo) = q11EdgeS000G036082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G036082F00.l.hi = N3.frac (2345190215373) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2345190215373 : Int) * 2199023255552 = (2345190215373 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F00LogValue.hi) = q11EdgeS000G036082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G036082F00.a.lo = N3.frac (851427932857) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (851427932857 : Int) * 549755813888 = (851427932857 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G036082F00AtanValue.lo = q11EdgeS000G036082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G036082F00.a.hi = N3.frac (425713966429) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (425713966429 : Int) * 274877906944 = (425713966429 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G036082F00AtanValue.hi = q11EdgeS000G036082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G036082F00_exact : edge (q11EdgeS000G036082X + frequencyEdge 0) q11EdgeS000G036082Y = q11EdgeS000G036082F00 := by
  rw [q11EdgeS000G036082F00U_exact]
  exact q11EdgeS000G036082F00AtU_exact

end Li2Lean.P0.Q11Data
end
