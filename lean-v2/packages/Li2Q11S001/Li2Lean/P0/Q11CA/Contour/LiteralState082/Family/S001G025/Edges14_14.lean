/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G025.Coordinates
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
def q11EdgeS001G025082E0U : Rat := ((3007525349919729131329 : Rat) / 1253160120374639605000)
def q11EdgeS001G025082E0LogArgument : Rat := ((9065923714480598595942961792657196929306241 : Rat) / 1570410287297381224857460033634556025000000)
def q11EdgeS001G025082E0AtanArgument : Rat := ((3007525349919729131329 : Rat) / 143927009525000000000)
theorem q11EdgeS001G025082E0U_exact : q11EdgeS001G025082X = q11EdgeS001G025082E0U := by
  have hBridge1 : q11EdgeS001G025082X = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hBridge2 : q11EdgeS001G025082E0U = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007525349919729131329 : Int) * 1253160120374639605000 = (3007525349919729131329 : Int) * 1253160120374639605000 := rfl
  have hBridge6 : q11EdgeS001G025082X = q11EdgeS001G025082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G025082E0LogArgument_exact : q11EdgeS001G025082E0U ^ 2 + q11EdgeS001G025082Y ^ 2 = q11EdgeS001G025082E0LogArgument := by
  have hBridge1 : q11EdgeS001G025082E0U = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hInt2 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007525349919729131329 : Int) * (3007525349919729131329 : Int) * (1570410287297381224857460033634556025000000 : Int) = (9045208730409789155217336792657196929306241 : Int) * 1253160120374639605000 * 1253160120374639605000 := rfl
  have hBridge6 : (q11EdgeS001G025082E0U * q11EdgeS001G025082E0U) = N3.frac (9045208730409789155217336792657196929306241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E0U ^ 2) = (q11EdgeS001G025082E0U * q11EdgeS001G025082E0U) := pow_two q11EdgeS001G025082E0U
  have hBridge8 : (q11EdgeS001G025082E0U ^ 2) = N3.frac (9045208730409789155217336792657196929306241) (1570410287297381224857460033634556025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt10 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28785401905000000 : Int) * (28785401905000000 : Int) * (62816411491895248994298401345382241 : Int) = (828599362832377629025000000000000 : Int) * 250632024074927921 * 250632024074927921 := rfl
  have hBridge14 : (q11EdgeS001G025082Y * q11EdgeS001G025082Y) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G025082Y ^ 2) = (q11EdgeS001G025082Y * q11EdgeS001G025082Y) := pow_two q11EdgeS001G025082Y
  have hBridge16 : (q11EdgeS001G025082Y ^ 2) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := hBridge15.trans hBridge14
  have hInt17 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9045208730409789155217336792657196929306241 : Int) * 62816411491895248994298401345382241 + (828599362832377629025000000000000 : Int) * 1570410287297381224857460033634556025000000) * (1570410287297381224857460033634556025000000 : Int) = (9065923714480598595942961792657196929306241 : Int) * 1570410287297381224857460033634556025000000 * 62816411491895248994298401345382241 := rfl
  have hBridge21 : ((q11EdgeS001G025082E0U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = N3.frac (9065923714480598595942961792657196929306241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G025082E0LogArgument = N3.frac (9065923714480598595942961792657196929306241) (1570410287297381224857460033634556025000000) := rfl
  have hInt23 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9065923714480598595942961792657196929306241 : Int) * 1570410287297381224857460033634556025000000 = (9065923714480598595942961792657196929306241 : Int) * 1570410287297381224857460033634556025000000 := rfl
  have hBridge26 : ((q11EdgeS001G025082E0U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = q11EdgeS001G025082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G025082E0AtanArgument_exact : q11EdgeS001G025082E0U / q11EdgeS001G025082Y = q11EdgeS001G025082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G025082E0U = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hBridge2 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28785401905000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007525349919729131329 : Int) * 250632024074927921 * (143927009525000000000 : Int) = (3007525349919729131329 : Int) * 1253160120374639605000 * (28785401905000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G025082E0U / q11EdgeS001G025082Y) = N3.frac (3007525349919729131329) (143927009525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G025082E0AtanArgument = N3.frac (3007525349919729131329) (143927009525000000000) := rfl
  have hInt10 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007525349919729131329 : Int) * 143927009525000000000 = (3007525349919729131329 : Int) * 143927009525000000000 := rfl
  have hBridge13 : (q11EdgeS001G025082E0U / q11EdgeS001G025082Y) = q11EdgeS001G025082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G025082E0LogK : Int := 3
def q11EdgeS001G025082E0LogDown : Rat := ((396715137965 : Rat) / 549755813888)
def q11EdgeS001G025082E0LogUp : Rat := ((793430275931 : Rat) / 1099511627776)
def q11EdgeS001G025082E0LogY : Rat := ((-153040675923 : Rat) / 946470951853)
theorem q11EdgeS001G025082E0LogK_exact : logRed q11EdgeS001G025082E0LogArgument = q11EdgeS001G025082E0LogK := by
  have hBridge1 : q11EdgeS001G025082E0LogArgument = N3.frac (9065923714480598595942961792657196929306241) (1570410287297381224857460033634556025000000) := rfl
  have hInt2 : (1570410287297381224857460033634556025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (360459514103164220879969144725391630367361 : Int) * 9065923714480598595942961792657196929306241 + (-2080920179555092087255036064641951544780068 : Int) * 1570410287297381224857460033634556025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G025082E0LogArgument.num = (9065923714480598595942961792657196929306241 : Int) ∧ q11EdgeS001G025082E0LogArgument.den = (1570410287297381224857460033634556025000000 : Nat) := N3.canonical hInt2 (360459514103164220879969144725391630367361) (-2080920179555092087255036064641951544780068) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9065923714480598595942961792657196929306241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9065923714480598595942961792657196929306241 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9065923714480598595942961792657196929306241 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570410287297381224857460033634556025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570410287297381224857460033634556025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570410287297381224857460033634556025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6281641149189524899429840134538224100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9065923714480598595942961792657196929306241 : Int) * 1 * (6281641149189524899429840134538224100000000 : Int) = (9065923714480598595942961792657196929306241 : Int) * 1570410287297381224857460033634556025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G025082E0LogArgument / pow2z (2 : Int)) = N3.frac (9065923714480598595942961792657196929306241) (6281641149189524899429840134538224100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6281641149189524899429840134538224100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6281641149189524899429840134538224099999999 rfl
  have hInt41 : (4 : Int) * 6281641149189524899429840134538224100000000 < (9065923714480598595942961792657196929306241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2071206546683696190109524839818694387918722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G025082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G025082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G025082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9065923714480598595942961792657196929306241 : Int) - (Nat.log2 1570410287297381224857460033634556025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G025082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G025082E0LogDown_exact : rdn (q11EdgeS001G025082E0LogArgument / pow2z q11EdgeS001G025082E0LogK) = q11EdgeS001G025082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G025082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G025082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082E0LogArgument = N3.frac (9065923714480598595942961792657196929306241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12563282298379049798859680269076448200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9065923714480598595942961792657196929306241 : Int) * 1 * (12563282298379049798859680269076448200000000 : Int) = (9065923714480598595942961792657196929306241 : Int) * 1570410287297381224857460033634556025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082E0LogArgument / pow2z q11EdgeS001G025082E0LogK) = N3.frac (9065923714480598595942961792657196929306241) (12563282298379049798859680269076448200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12563282298379049798859680269076448200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (793430275930 : Int) * 12563282298379049798859680269076448200000000 ≤ (9065923714480598595942961792657196929306241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12229150955658915050186658512542014305750016 rfl
  have hInt18 : (9065923714480598595942961792657196929306241 : Int) * 1099511627776 < ((793430275930 : Int)+1) * 12563282298379049798859680269076448200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 334131342720134748673021756534433894249983 rfl
  have hBridge19 : (rdn (q11EdgeS001G025082E0LogArgument / pow2z q11EdgeS001G025082E0LogK)) = N3.frac (793430275930) 1099511627776 := root129_rdn_cert (793430275930 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082E0LogDown = N3.frac (396715137965) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793430275930 : Int) * 549755813888 = (396715137965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G025082E0LogArgument / pow2z q11EdgeS001G025082E0LogK)) = q11EdgeS001G025082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082E0LogUp_exact : rup (q11EdgeS001G025082E0LogArgument / pow2z q11EdgeS001G025082E0LogK) = q11EdgeS001G025082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G025082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G025082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082E0LogArgument = N3.frac (9065923714480598595942961792657196929306241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12563282298379049798859680269076448200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9065923714480598595942961792657196929306241 : Int) * 1 * (12563282298379049798859680269076448200000000 : Int) = (9065923714480598595942961792657196929306241 : Int) * 1570410287297381224857460033634556025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082E0LogArgument / pow2z q11EdgeS001G025082E0LogK) = N3.frac (9065923714480598595942961792657196929306241) (12563282298379049798859680269076448200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12563282298379049798859680269076448200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((793430275931 : Int)-1) * 12563282298379049798859680269076448200000000 < (9065923714480598595942961792657196929306241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12229150955658915050186658512542014305750015 rfl
  have hInt18 : (9065923714480598595942961792657196929306241 : Int) * 1099511627776 ≤ (793430275931 : Int) * 12563282298379049798859680269076448200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 334131342720134748673021756534433894249984 rfl
  have hBridge19 : (rup (q11EdgeS001G025082E0LogArgument / pow2z q11EdgeS001G025082E0LogK)) = N3.frac (793430275931) 1099511627776 := root129_rup_cert (793430275931 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082E0LogUp = N3.frac (793430275931) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793430275931 : Int) * 1099511627776 = (793430275931 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G025082E0LogArgument / pow2z q11EdgeS001G025082E0LogK)) = q11EdgeS001G025082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082E0LogY_exact : logCoordinate q11EdgeS001G025082E0LogDown = q11EdgeS001G025082E0LogY := by
  have hBridge1 : q11EdgeS001G025082E0LogDown = N3.frac (396715137965) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((396715137965 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-153040675923 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G025082E0LogDown - (1 : Rat)) = N3.frac (-153040675923) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((396715137965 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (946470951853 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G025082E0LogDown + (1 : Rat)) = N3.frac (946470951853) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-153040675923 : Int) * 549755813888 * (946470951853 : Int) = (-153040675923 : Int) * 549755813888 * (946470951853 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G025082E0LogDown - (1 : Rat)) / (q11EdgeS001G025082E0LogDown + (1 : Rat))) = N3.frac (-153040675923) (946470951853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G025082E0LogDown = ((q11EdgeS001G025082E0LogDown - (1 : Rat)) / (q11EdgeS001G025082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G025082E0LogDown = N3.frac (-153040675923) (946470951853) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G025082E0LogY = N3.frac (-153040675923) (946470951853) := rfl
  have hInt23 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-153040675923 : Int) * 946470951853 = (-153040675923 : Int) * 946470951853 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G025082E0LogDown = q11EdgeS001G025082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G025082E0LogH0 : Rat := ((32008412579933090395232692667419930122467731911719589163242164985305028912599058564046878045888767016403565358756497513524 : Rat) / 31727480450730976234481160035136316215047134876596482340707824038603050655685616234905027053988613581601517389179466387695)
def q11EdgeS001G025082E0LogH1 : Rat := ((35983956674381594656153281626783820685092472776712928980299088190756953956899449254659655976717303 : Rat) / 106253259283863378413762584557058319199933445116890699072693353434617976807548537917674203183786565)
def q11EdgeS001G025082E0LogH2 : Rat := ((8058191904391885056403781340707320567020720033050946294523443830333311904 : Rat) / 39537247094659972258200597016864518516818515084043764856478484888631204095)
def q11EdgeS001G025082E0LogH3 : Rat := ((1287217445528709393455319979110216920909025304673 : Rat) / 8827177170996766478316439633076233480202277013691)
def q11EdgeS001G025082E0LogH4 : Rat := ((10064672926099480692587060 : Rat) / 88684919007450860569227291)
def q11EdgeS001G025082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082E0LogP1 : Rat := ((23421448486968711901929 : Rat) / 895807262701523844133609)
def q11EdgeS001G025082E0LogP2 : Rat := ((548564249227728964014548717807926900513921041 : Rat) / 802470651908796952574221784825112134563843364881)
def q11EdgeS001G025082E0LogP3 : Rat := ((12848169305079919930636547842851565030494793767162436345168441588089 : Rat) / 718859038084726768330919945761173063942154819709886633754154270702385529)
def q11EdgeS001G025082E0LogP4 : Rat := ((300922735530781937292238365967576317722700373076313719806737308145740061263920636382523681 : Rat) / 643959147174929566144015663982171631514748152223579994379959717785563495803324472228328504144161)
def q11EdgeS001G025082E0LogP5 : Rat := ((7048046348791918447059144451941327711601869621907478603649089466644020321321342834491837324514023515398392080649 : Rat) / 576863280922381386081475637002478476637220634119936042558324073429146375557920295180091400981611156029118497985081207049)
def q11EdgeS001G025082E0LogP6 : Rat := ((165075454491997832624330833406691833610519085794617627494184642286817919872706807780657915611178110347351718379384717958007944346671921 : Rat) / 516758316636098650357606581001579472045606800382955045408245264841044198585692450186364183035351766637781497438151182518114706256463091348609841)
theorem q11EdgeS001G025082E0LogH6_exact : hsum (q11EdgeS001G025082E0LogY ^ 2) 6 0 = q11EdgeS001G025082E0LogH6 := by
  have hBridge1 : q11EdgeS001G025082E0LogY = N3.frac (-153040675923) (946470951853) := rfl
  have hInt2 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153040675923 : Int) * (-153040675923 : Int) * (895807262701523844133609 : Int) = (23421448486968711901929 : Int) * 946470951853 * 946470951853 := rfl
  have hBridge6 : (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) = N3.frac (23421448486968711901929) (895807262701523844133609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E0LogY ^ 2) = (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) := pow_two q11EdgeS001G025082E0LogY
  have hBridge8 : (q11EdgeS001G025082E0LogY ^ 2) = N3.frac (23421448486968711901929) (895807262701523844133609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G025082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G025082E0LogH5_exact : hsum (q11EdgeS001G025082E0LogY ^ 2) 5 1 = q11EdgeS001G025082E0LogH5 := by
  have hBridge1 : q11EdgeS001G025082E0LogY = N3.frac (-153040675923) (946470951853) := rfl
  have hInt2 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153040675923 : Int) * (-153040675923 : Int) * (895807262701523844133609 : Int) = (23421448486968711901929 : Int) * 946470951853 * 946470951853 := rfl
  have hBridge6 : (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) = N3.frac (23421448486968711901929) (895807262701523844133609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E0LogY ^ 2) = (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) := pow_two q11EdgeS001G025082E0LogY
  have hBridge8 : (q11EdgeS001G025082E0LogY ^ 2) = N3.frac (23421448486968711901929) (895807262701523844133609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23421448486968711901929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 895807262701523844133609 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G025082E0LogY ^ 2) * q11EdgeS001G025082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082E0LogY ^ 2) * q11EdgeS001G025082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082E0LogY ^ 2) * q11EdgeS001G025082E0LogH6)) = q11EdgeS001G025082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082E0LogY ^ 2) 5 0 q11EdgeS001G025082E0LogH6 q11EdgeS001G025082E0LogH5 q11EdgeS001G025082E0LogH6_exact hBridge32
theorem q11EdgeS001G025082E0LogH4_exact : hsum (q11EdgeS001G025082E0LogY ^ 2) 4 2 = q11EdgeS001G025082E0LogH4 := by
  have hBridge1 : q11EdgeS001G025082E0LogY = N3.frac (-153040675923) (946470951853) := rfl
  have hInt2 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153040675923 : Int) * (-153040675923 : Int) * (895807262701523844133609 : Int) = (23421448486968711901929 : Int) * 946470951853 * 946470951853 := rfl
  have hBridge6 : (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) = N3.frac (23421448486968711901929) (895807262701523844133609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E0LogY ^ 2) = (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) := pow_two q11EdgeS001G025082E0LogY
  have hBridge8 : (q11EdgeS001G025082E0LogY ^ 2) = N3.frac (23421448486968711901929) (895807262701523844133609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082E0LogH4 = N3.frac (10064672926099480692587060) (88684919007450860569227291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9853879889716762285469699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23421448486968711901929 : Int) * (1 : Int) * (9853879889716762285469699 : Int) = (23421448486968711901929 : Int) * 895807262701523844133609 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G025082E0LogY ^ 2) * q11EdgeS001G025082E0LogH5) = N3.frac (23421448486968711901929) (9853879889716762285469699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9853879889716762285469699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88684919007450860569227291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9853879889716762285469699 + (23421448486968711901929 : Int) * 9) * (88684919007450860569227291 : Int) = (10064672926099480692587060 : Int) * 9 * 9853879889716762285469699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082E0LogY ^ 2) * q11EdgeS001G025082E0LogH5)) = N3.frac (10064672926099480692587060) (88684919007450860569227291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88684919007450860569227291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88684919007450860569227291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10064672926099480692587060 : Int) * 88684919007450860569227291 = (10064672926099480692587060 : Int) * 88684919007450860569227291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082E0LogY ^ 2) * q11EdgeS001G025082E0LogH5)) = q11EdgeS001G025082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082E0LogY ^ 2) 4 1 q11EdgeS001G025082E0LogH5 q11EdgeS001G025082E0LogH4 q11EdgeS001G025082E0LogH5_exact hBridge32
theorem q11EdgeS001G025082E0LogH3_exact : hsum (q11EdgeS001G025082E0LogY ^ 2) 3 3 = q11EdgeS001G025082E0LogH3 := by
  have hBridge1 : q11EdgeS001G025082E0LogY = N3.frac (-153040675923) (946470951853) := rfl
  have hInt2 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153040675923 : Int) * (-153040675923 : Int) * (895807262701523844133609 : Int) = (23421448486968711901929 : Int) * 946470951853 * 946470951853 := rfl
  have hBridge6 : (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) = N3.frac (23421448486968711901929) (895807262701523844133609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E0LogY ^ 2) = (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) := pow_two q11EdgeS001G025082E0LogY
  have hBridge8 : (q11EdgeS001G025082E0LogY ^ 2) = N3.frac (23421448486968711901929) (895807262701523844133609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082E0LogH3 = N3.frac (1287217445528709393455319979110216920909025304673) (8827177170996766478316439633076233480202277013691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082E0LogH4 = N3.frac (10064672926099480692587060) (88684919007450860569227291) := rfl
  have hInt19 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88684919007450860569227291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8827177170996766478316439633076233480202277013691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23421448486968711901929 : Int) * (10064672926099480692587060 : Int) * (8827177170996766478316439633076233480202277013691 : Int) = (26192135386314182267257174385040709451557159860 : Int) * 895807262701523844133609 * 88684919007450860569227291 := rfl
  have hBridge23 : ((q11EdgeS001G025082E0LogY ^ 2) * q11EdgeS001G025082E0LogH4) = N3.frac (26192135386314182267257174385040709451557159860) (8827177170996766478316439633076233480202277013691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8827177170996766478316439633076233480202277013691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8827177170996766478316439633076233480202277013691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8827177170996766478316439633076233480202277013691 + (26192135386314182267257174385040709451557159860 : Int) * 7) * (8827177170996766478316439633076233480202277013691 : Int) = (1287217445528709393455319979110216920909025304673 : Int) * 7 * 8827177170996766478316439633076233480202277013691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082E0LogY ^ 2) * q11EdgeS001G025082E0LogH4)) = N3.frac (1287217445528709393455319979110216920909025304673) (8827177170996766478316439633076233480202277013691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8827177170996766478316439633076233480202277013691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8827177170996766478316439633076233480202277013691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1287217445528709393455319979110216920909025304673 : Int) * 8827177170996766478316439633076233480202277013691 = (1287217445528709393455319979110216920909025304673 : Int) * 8827177170996766478316439633076233480202277013691 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082E0LogY ^ 2) * q11EdgeS001G025082E0LogH4)) = q11EdgeS001G025082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082E0LogY ^ 2) 3 2 q11EdgeS001G025082E0LogH4 q11EdgeS001G025082E0LogH3 q11EdgeS001G025082E0LogH4_exact hBridge32
theorem q11EdgeS001G025082E0LogH2_exact : hsum (q11EdgeS001G025082E0LogY ^ 2) 2 4 = q11EdgeS001G025082E0LogH2 := by
  have hBridge1 : q11EdgeS001G025082E0LogY = N3.frac (-153040675923) (946470951853) := rfl
  have hInt2 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153040675923 : Int) * (-153040675923 : Int) * (895807262701523844133609 : Int) = (23421448486968711901929 : Int) * 946470951853 * 946470951853 := rfl
  have hBridge6 : (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) = N3.frac (23421448486968711901929) (895807262701523844133609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E0LogY ^ 2) = (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) := pow_two q11EdgeS001G025082E0LogY
  have hBridge8 : (q11EdgeS001G025082E0LogY ^ 2) = N3.frac (23421448486968711901929) (895807262701523844133609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082E0LogH2 = N3.frac (8058191904391885056403781340707320567020720033050946294523443830333311904) (39537247094659972258200597016864518516818515084043764856478484888631204095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082E0LogH3 = N3.frac (1287217445528709393455319979110216920909025304673) (8827177170996766478316439633076233480202277013691) := rfl
  have hInt19 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8827177170996766478316439633076233480202277013691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7907449418931994451640119403372903703363703016808752971295696977726240819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23421448486968711901929 : Int) * (1287217445528709393455319979110216920909025304673 : Int) * (7907449418931994451640119403372903703363703016808752971295696977726240819 : Int) = (30148497091978120952732387466883372731403403248438664645549370521414217 : Int) * 895807262701523844133609 * 8827177170996766478316439633076233480202277013691 := rfl
  have hBridge23 : ((q11EdgeS001G025082E0LogY ^ 2) * q11EdgeS001G025082E0LogH3) = N3.frac (30148497091978120952732387466883372731403403248438664645549370521414217) (7907449418931994451640119403372903703363703016808752971295696977726240819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7907449418931994451640119403372903703363703016808752971295696977726240819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39537247094659972258200597016864518516818515084043764856478484888631204095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7907449418931994451640119403372903703363703016808752971295696977726240819 + (30148497091978120952732387466883372731403403248438664645549370521414217 : Int) * 5) * (39537247094659972258200597016864518516818515084043764856478484888631204095 : Int) = (8058191904391885056403781340707320567020720033050946294523443830333311904 : Int) * 5 * 7907449418931994451640119403372903703363703016808752971295696977726240819 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082E0LogY ^ 2) * q11EdgeS001G025082E0LogH3)) = N3.frac (8058191904391885056403781340707320567020720033050946294523443830333311904) (39537247094659972258200597016864518516818515084043764856478484888631204095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39537247094659972258200597016864518516818515084043764856478484888631204095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39537247094659972258200597016864518516818515084043764856478484888631204095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8058191904391885056403781340707320567020720033050946294523443830333311904 : Int) * 39537247094659972258200597016864518516818515084043764856478484888631204095 = (8058191904391885056403781340707320567020720033050946294523443830333311904 : Int) * 39537247094659972258200597016864518516818515084043764856478484888631204095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082E0LogY ^ 2) * q11EdgeS001G025082E0LogH3)) = q11EdgeS001G025082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082E0LogY ^ 2) 2 3 q11EdgeS001G025082E0LogH3 q11EdgeS001G025082E0LogH2 q11EdgeS001G025082E0LogH3_exact hBridge32
theorem q11EdgeS001G025082E0LogH1_exact : hsum (q11EdgeS001G025082E0LogY ^ 2) 1 5 = q11EdgeS001G025082E0LogH1 := by
  have hBridge1 : q11EdgeS001G025082E0LogY = N3.frac (-153040675923) (946470951853) := rfl
  have hInt2 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153040675923 : Int) * (-153040675923 : Int) * (895807262701523844133609 : Int) = (23421448486968711901929 : Int) * 946470951853 * 946470951853 := rfl
  have hBridge6 : (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) = N3.frac (23421448486968711901929) (895807262701523844133609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E0LogY ^ 2) = (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) := pow_two q11EdgeS001G025082E0LogY
  have hBridge8 : (q11EdgeS001G025082E0LogY ^ 2) = N3.frac (23421448486968711901929) (895807262701523844133609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082E0LogH1 = N3.frac (35983956674381594656153281626783820685092472776712928980299088190756953956899449254659655976717303) (106253259283863378413762584557058319199933445116890699072693353434617976807548537917674203183786565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082E0LogH2 = N3.frac (8058191904391885056403781340707320567020720033050946294523443830333311904) (39537247094659972258200597016864518516818515084043764856478484888631204095) := rfl
  have hInt19 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39537247094659972258200597016864518516818515084043764856478484888631204095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35417753094621126137920861519019439733311148372296899690897784478205992269182845972558067727928855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23421448486968711901929 : Int) * (8058191904391885056403781340707320567020720033050946294523443830333311904 : Int) * (35417753094621126137920861519019439733311148372296899690897784478205992269182845972558067727928855 : Int) = (188734526586822839410806702588126983927108134805343096467101237516987229238867760700529416262816 : Int) * 895807262701523844133609 * 39537247094659972258200597016864518516818515084043764856478484888631204095 := rfl
  have hBridge23 : ((q11EdgeS001G025082E0LogY ^ 2) * q11EdgeS001G025082E0LogH2) = N3.frac (188734526586822839410806702588126983927108134805343096467101237516987229238867760700529416262816) (35417753094621126137920861519019439733311148372296899690897784478205992269182845972558067727928855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35417753094621126137920861519019439733311148372296899690897784478205992269182845972558067727928855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106253259283863378413762584557058319199933445116890699072693353434617976807548537917674203183786565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35417753094621126137920861519019439733311148372296899690897784478205992269182845972558067727928855 + (188734526586822839410806702588126983927108134805343096467101237516987229238867760700529416262816 : Int) * 3) * (106253259283863378413762584557058319199933445116890699072693353434617976807548537917674203183786565 : Int) = (35983956674381594656153281626783820685092472776712928980299088190756953956899449254659655976717303 : Int) * 3 * 35417753094621126137920861519019439733311148372296899690897784478205992269182845972558067727928855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082E0LogY ^ 2) * q11EdgeS001G025082E0LogH2)) = N3.frac (35983956674381594656153281626783820685092472776712928980299088190756953956899449254659655976717303) (106253259283863378413762584557058319199933445116890699072693353434617976807548537917674203183786565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106253259283863378413762584557058319199933445116890699072693353434617976807548537917674203183786565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106253259283863378413762584557058319199933445116890699072693353434617976807548537917674203183786565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35983956674381594656153281626783820685092472776712928980299088190756953956899449254659655976717303 : Int) * 106253259283863378413762584557058319199933445116890699072693353434617976807548537917674203183786565 = (35983956674381594656153281626783820685092472776712928980299088190756953956899449254659655976717303 : Int) * 106253259283863378413762584557058319199933445116890699072693353434617976807548537917674203183786565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082E0LogY ^ 2) * q11EdgeS001G025082E0LogH2)) = q11EdgeS001G025082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082E0LogY ^ 2) 1 4 q11EdgeS001G025082E0LogH2 q11EdgeS001G025082E0LogH1 q11EdgeS001G025082E0LogH2_exact hBridge32
theorem q11EdgeS001G025082E0LogH0_exact : hsum (q11EdgeS001G025082E0LogY ^ 2) 0 6 = q11EdgeS001G025082E0LogH0 := by
  have hBridge1 : q11EdgeS001G025082E0LogY = N3.frac (-153040675923) (946470951853) := rfl
  have hInt2 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153040675923 : Int) * (-153040675923 : Int) * (895807262701523844133609 : Int) = (23421448486968711901929 : Int) * 946470951853 * 946470951853 := rfl
  have hBridge6 : (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) = N3.frac (23421448486968711901929) (895807262701523844133609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E0LogY ^ 2) = (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) := pow_two q11EdgeS001G025082E0LogY
  have hBridge8 : (q11EdgeS001G025082E0LogY ^ 2) = N3.frac (23421448486968711901929) (895807262701523844133609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082E0LogH0 = N3.frac (32008412579933090395232692667419930122467731911719589163242164985305028912599058564046878045888767016403565358756497513524) (31727480450730976234481160035136316215047134876596482340707824038603050655685616234905027053988613581601517389179466387695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082E0LogH1 = N3.frac (35983956674381594656153281626783820685092472776712928980299088190756953956899449254659655976717303) (106253259283863378413762584557058319199933445116890699072693353434617976807548537917674203183786565) := rfl
  have hInt19 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106253259283863378413762584557058319199933445116890699072693353434617976807548537917674203183786565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31727480450730976234481160035136316215047134876596482340707824038603050655685616234905027053988613581601517389179466387695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23421448486968711901929 : Int) * (35983956674381594656153281626783820685092472776712928980299088190756953956899449254659655976717303 : Int) * (31727480450730976234481160035136316215047134876596482340707824038603050655685616234905027053988613581601517389179466387695 : Int) = (280932129202114160751532632283613907420597035123106822534340946701978256913442329141850991900153434802047969577031125829 : Int) * 895807262701523844133609 * 106253259283863378413762584557058319199933445116890699072693353434617976807548537917674203183786565 := rfl
  have hBridge23 : ((q11EdgeS001G025082E0LogY ^ 2) * q11EdgeS001G025082E0LogH1) = N3.frac (280932129202114160751532632283613907420597035123106822534340946701978256913442329141850991900153434802047969577031125829) (31727480450730976234481160035136316215047134876596482340707824038603050655685616234905027053988613581601517389179466387695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31727480450730976234481160035136316215047134876596482340707824038603050655685616234905027053988613581601517389179466387695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31727480450730976234481160035136316215047134876596482340707824038603050655685616234905027053988613581601517389179466387695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31727480450730976234481160035136316215047134876596482340707824038603050655685616234905027053988613581601517389179466387695 + (280932129202114160751532632283613907420597035123106822534340946701978256913442329141850991900153434802047969577031125829 : Int) * 1) * (31727480450730976234481160035136316215047134876596482340707824038603050655685616234905027053988613581601517389179466387695 : Int) = (32008412579933090395232692667419930122467731911719589163242164985305028912599058564046878045888767016403565358756497513524 : Int) * 1 * 31727480450730976234481160035136316215047134876596482340707824038603050655685616234905027053988613581601517389179466387695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082E0LogY ^ 2) * q11EdgeS001G025082E0LogH1)) = N3.frac (32008412579933090395232692667419930122467731911719589163242164985305028912599058564046878045888767016403565358756497513524) (31727480450730976234481160035136316215047134876596482340707824038603050655685616234905027053988613581601517389179466387695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31727480450730976234481160035136316215047134876596482340707824038603050655685616234905027053988613581601517389179466387695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31727480450730976234481160035136316215047134876596482340707824038603050655685616234905027053988613581601517389179466387695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32008412579933090395232692667419930122467731911719589163242164985305028912599058564046878045888767016403565358756497513524 : Int) * 31727480450730976234481160035136316215047134876596482340707824038603050655685616234905027053988613581601517389179466387695 = (32008412579933090395232692667419930122467731911719589163242164985305028912599058564046878045888767016403565358756497513524 : Int) * 31727480450730976234481160035136316215047134876596482340707824038603050655685616234905027053988613581601517389179466387695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082E0LogY ^ 2) * q11EdgeS001G025082E0LogH1)) = q11EdgeS001G025082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082E0LogY ^ 2) 0 5 q11EdgeS001G025082E0LogH1 q11EdgeS001G025082E0LogH0 q11EdgeS001G025082E0LogH1_exact hBridge32
theorem q11EdgeS001G025082E0LogP0_exact : (q11EdgeS001G025082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G025082E0LogP0 := by
  have hBridge1 : q11EdgeS001G025082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G025082E0LogP1_exact : (q11EdgeS001G025082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G025082E0LogP1 := by
  have hBridge1 : q11EdgeS001G025082E0LogP1 = N3.frac (23421448486968711901929) (895807262701523844133609) := rfl
  have hBridge2 : q11EdgeS001G025082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082E0LogY = N3.frac (-153040675923) (946470951853) := rfl
  have hInt4 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153040675923 : Int) * (-153040675923 : Int) * (895807262701523844133609 : Int) = (23421448486968711901929 : Int) * 946470951853 * 946470951853 := rfl
  have hBridge8 : (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) = N3.frac (23421448486968711901929) (895807262701523844133609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E0LogY ^ 2) = (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) := pow_two q11EdgeS001G025082E0LogY
  have hBridge10 : (q11EdgeS001G025082E0LogY ^ 2) = N3.frac (23421448486968711901929) (895807262701523844133609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23421448486968711901929 : Int) * (895807262701523844133609 : Int) = (23421448486968711901929 : Int) * 1 * 895807262701523844133609 := rfl
  have hBridge15 : (q11EdgeS001G025082E0LogP0 * (q11EdgeS001G025082E0LogY ^ 2)) = N3.frac (23421448486968711901929) (895807262701523844133609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23421448486968711901929 : Int) * 895807262701523844133609 = (23421448486968711901929 : Int) * 895807262701523844133609 := rfl
  have hBridge19 : (q11EdgeS001G025082E0LogP0 * (q11EdgeS001G025082E0LogY ^ 2)) = q11EdgeS001G025082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E0LogY ^ 2) 0 q11EdgeS001G025082E0LogP0 q11EdgeS001G025082E0LogP1 q11EdgeS001G025082E0LogP0_exact hBridge19
theorem q11EdgeS001G025082E0LogP2_exact : (q11EdgeS001G025082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G025082E0LogP2 := by
  have hBridge1 : q11EdgeS001G025082E0LogP2 = N3.frac (548564249227728964014548717807926900513921041) (802470651908796952574221784825112134563843364881) := rfl
  have hBridge2 : q11EdgeS001G025082E0LogP1 = N3.frac (23421448486968711901929) (895807262701523844133609) := rfl
  have hBridge3 : q11EdgeS001G025082E0LogY = N3.frac (-153040675923) (946470951853) := rfl
  have hInt4 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153040675923 : Int) * (-153040675923 : Int) * (895807262701523844133609 : Int) = (23421448486968711901929 : Int) * 946470951853 * 946470951853 := rfl
  have hBridge8 : (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) = N3.frac (23421448486968711901929) (895807262701523844133609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E0LogY ^ 2) = (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) := pow_two q11EdgeS001G025082E0LogY
  have hBridge10 : (q11EdgeS001G025082E0LogY ^ 2) = N3.frac (23421448486968711901929) (895807262701523844133609) := hBridge9.trans hBridge8
  have hInt11 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (802470651908796952574221784825112134563843364881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23421448486968711901929 : Int) * (23421448486968711901929 : Int) * (802470651908796952574221784825112134563843364881 : Int) = (548564249227728964014548717807926900513921041 : Int) * 895807262701523844133609 * 895807262701523844133609 := rfl
  have hBridge15 : (q11EdgeS001G025082E0LogP1 * (q11EdgeS001G025082E0LogY ^ 2)) = N3.frac (548564249227728964014548717807926900513921041) (802470651908796952574221784825112134563843364881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (802470651908796952574221784825112134563843364881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (802470651908796952574221784825112134563843364881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (548564249227728964014548717807926900513921041 : Int) * 802470651908796952574221784825112134563843364881 = (548564249227728964014548717807926900513921041 : Int) * 802470651908796952574221784825112134563843364881 := rfl
  have hBridge19 : (q11EdgeS001G025082E0LogP1 * (q11EdgeS001G025082E0LogY ^ 2)) = q11EdgeS001G025082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E0LogY ^ 2) 1 q11EdgeS001G025082E0LogP1 q11EdgeS001G025082E0LogP2 q11EdgeS001G025082E0LogP1_exact hBridge19
theorem q11EdgeS001G025082E0LogP3_exact : (q11EdgeS001G025082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G025082E0LogP3 := by
  have hBridge1 : q11EdgeS001G025082E0LogP3 = N3.frac (12848169305079919930636547842851565030494793767162436345168441588089) (718859038084726768330919945761173063942154819709886633754154270702385529) := rfl
  have hBridge2 : q11EdgeS001G025082E0LogP2 = N3.frac (548564249227728964014548717807926900513921041) (802470651908796952574221784825112134563843364881) := rfl
  have hBridge3 : q11EdgeS001G025082E0LogY = N3.frac (-153040675923) (946470951853) := rfl
  have hInt4 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153040675923 : Int) * (-153040675923 : Int) * (895807262701523844133609 : Int) = (23421448486968711901929 : Int) * 946470951853 * 946470951853 := rfl
  have hBridge8 : (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) = N3.frac (23421448486968711901929) (895807262701523844133609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E0LogY ^ 2) = (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) := pow_two q11EdgeS001G025082E0LogY
  have hBridge10 : (q11EdgeS001G025082E0LogY ^ 2) = N3.frac (23421448486968711901929) (895807262701523844133609) := hBridge9.trans hBridge8
  have hInt11 : (802470651908796952574221784825112134563843364881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (718859038084726768330919945761173063942154819709886633754154270702385529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (548564249227728964014548717807926900513921041 : Int) * (23421448486968711901929 : Int) * (718859038084726768330919945761173063942154819709886633754154270702385529 : Int) = (12848169305079919930636547842851565030494793767162436345168441588089 : Int) * 802470651908796952574221784825112134563843364881 * 895807262701523844133609 := rfl
  have hBridge15 : (q11EdgeS001G025082E0LogP2 * (q11EdgeS001G025082E0LogY ^ 2)) = N3.frac (12848169305079919930636547842851565030494793767162436345168441588089) (718859038084726768330919945761173063942154819709886633754154270702385529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (718859038084726768330919945761173063942154819709886633754154270702385529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (718859038084726768330919945761173063942154819709886633754154270702385529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12848169305079919930636547842851565030494793767162436345168441588089 : Int) * 718859038084726768330919945761173063942154819709886633754154270702385529 = (12848169305079919930636547842851565030494793767162436345168441588089 : Int) * 718859038084726768330919945761173063942154819709886633754154270702385529 := rfl
  have hBridge19 : (q11EdgeS001G025082E0LogP2 * (q11EdgeS001G025082E0LogY ^ 2)) = q11EdgeS001G025082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E0LogY ^ 2) 2 q11EdgeS001G025082E0LogP2 q11EdgeS001G025082E0LogP3 q11EdgeS001G025082E0LogP2_exact hBridge19
theorem q11EdgeS001G025082E0LogP4_exact : (q11EdgeS001G025082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G025082E0LogP4 := by
  have hBridge1 : q11EdgeS001G025082E0LogP4 = N3.frac (300922735530781937292238365967576317722700373076313719806737308145740061263920636382523681) (643959147174929566144015663982171631514748152223579994379959717785563495803324472228328504144161) := rfl
  have hBridge2 : q11EdgeS001G025082E0LogP3 = N3.frac (12848169305079919930636547842851565030494793767162436345168441588089) (718859038084726768330919945761173063942154819709886633754154270702385529) := rfl
  have hBridge3 : q11EdgeS001G025082E0LogY = N3.frac (-153040675923) (946470951853) := rfl
  have hInt4 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153040675923 : Int) * (-153040675923 : Int) * (895807262701523844133609 : Int) = (23421448486968711901929 : Int) * 946470951853 * 946470951853 := rfl
  have hBridge8 : (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) = N3.frac (23421448486968711901929) (895807262701523844133609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E0LogY ^ 2) = (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) := pow_two q11EdgeS001G025082E0LogY
  have hBridge10 : (q11EdgeS001G025082E0LogY ^ 2) = N3.frac (23421448486968711901929) (895807262701523844133609) := hBridge9.trans hBridge8
  have hInt11 : (718859038084726768330919945761173063942154819709886633754154270702385529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (643959147174929566144015663982171631514748152223579994379959717785563495803324472228328504144161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12848169305079919930636547842851565030494793767162436345168441588089 : Int) * (23421448486968711901929 : Int) * (643959147174929566144015663982171631514748152223579994379959717785563495803324472228328504144161 : Int) = (300922735530781937292238365967576317722700373076313719806737308145740061263920636382523681 : Int) * 718859038084726768330919945761173063942154819709886633754154270702385529 * 895807262701523844133609 := rfl
  have hBridge15 : (q11EdgeS001G025082E0LogP3 * (q11EdgeS001G025082E0LogY ^ 2)) = N3.frac (300922735530781937292238365967576317722700373076313719806737308145740061263920636382523681) (643959147174929566144015663982171631514748152223579994379959717785563495803324472228328504144161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (643959147174929566144015663982171631514748152223579994379959717785563495803324472228328504144161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (643959147174929566144015663982171631514748152223579994379959717785563495803324472228328504144161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (300922735530781937292238365967576317722700373076313719806737308145740061263920636382523681 : Int) * 643959147174929566144015663982171631514748152223579994379959717785563495803324472228328504144161 = (300922735530781937292238365967576317722700373076313719806737308145740061263920636382523681 : Int) * 643959147174929566144015663982171631514748152223579994379959717785563495803324472228328504144161 := rfl
  have hBridge19 : (q11EdgeS001G025082E0LogP3 * (q11EdgeS001G025082E0LogY ^ 2)) = q11EdgeS001G025082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E0LogY ^ 2) 3 q11EdgeS001G025082E0LogP3 q11EdgeS001G025082E0LogP4 q11EdgeS001G025082E0LogP3_exact hBridge19
theorem q11EdgeS001G025082E0LogP5_exact : (q11EdgeS001G025082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G025082E0LogP5 := by
  have hBridge1 : q11EdgeS001G025082E0LogP5 = N3.frac (7048046348791918447059144451941327711601869621907478603649089466644020321321342834491837324514023515398392080649) (576863280922381386081475637002478476637220634119936042558324073429146375557920295180091400981611156029118497985081207049) := rfl
  have hBridge2 : q11EdgeS001G025082E0LogP4 = N3.frac (300922735530781937292238365967576317722700373076313719806737308145740061263920636382523681) (643959147174929566144015663982171631514748152223579994379959717785563495803324472228328504144161) := rfl
  have hBridge3 : q11EdgeS001G025082E0LogY = N3.frac (-153040675923) (946470951853) := rfl
  have hInt4 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153040675923 : Int) * (-153040675923 : Int) * (895807262701523844133609 : Int) = (23421448486968711901929 : Int) * 946470951853 * 946470951853 := rfl
  have hBridge8 : (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) = N3.frac (23421448486968711901929) (895807262701523844133609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E0LogY ^ 2) = (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) := pow_two q11EdgeS001G025082E0LogY
  have hBridge10 : (q11EdgeS001G025082E0LogY ^ 2) = N3.frac (23421448486968711901929) (895807262701523844133609) := hBridge9.trans hBridge8
  have hInt11 : (643959147174929566144015663982171631514748152223579994379959717785563495803324472228328504144161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (576863280922381386081475637002478476637220634119936042558324073429146375557920295180091400981611156029118497985081207049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (300922735530781937292238365967576317722700373076313719806737308145740061263920636382523681 : Int) * (23421448486968711901929 : Int) * (576863280922381386081475637002478476637220634119936042558324073429146375557920295180091400981611156029118497985081207049 : Int) = (7048046348791918447059144451941327711601869621907478603649089466644020321321342834491837324514023515398392080649 : Int) * 643959147174929566144015663982171631514748152223579994379959717785563495803324472228328504144161 * 895807262701523844133609 := rfl
  have hBridge15 : (q11EdgeS001G025082E0LogP4 * (q11EdgeS001G025082E0LogY ^ 2)) = N3.frac (7048046348791918447059144451941327711601869621907478603649089466644020321321342834491837324514023515398392080649) (576863280922381386081475637002478476637220634119936042558324073429146375557920295180091400981611156029118497985081207049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (576863280922381386081475637002478476637220634119936042558324073429146375557920295180091400981611156029118497985081207049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (576863280922381386081475637002478476637220634119936042558324073429146375557920295180091400981611156029118497985081207049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7048046348791918447059144451941327711601869621907478603649089466644020321321342834491837324514023515398392080649 : Int) * 576863280922381386081475637002478476637220634119936042558324073429146375557920295180091400981611156029118497985081207049 = (7048046348791918447059144451941327711601869621907478603649089466644020321321342834491837324514023515398392080649 : Int) * 576863280922381386081475637002478476637220634119936042558324073429146375557920295180091400981611156029118497985081207049 := rfl
  have hBridge19 : (q11EdgeS001G025082E0LogP4 * (q11EdgeS001G025082E0LogY ^ 2)) = q11EdgeS001G025082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E0LogY ^ 2) 4 q11EdgeS001G025082E0LogP4 q11EdgeS001G025082E0LogP5 q11EdgeS001G025082E0LogP4_exact hBridge19
theorem q11EdgeS001G025082E0LogP6_exact : (q11EdgeS001G025082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G025082E0LogP6 := by
  have hBridge1 : q11EdgeS001G025082E0LogP6 = N3.frac (165075454491997832624330833406691833610519085794617627494184642286817919872706807780657915611178110347351718379384717958007944346671921) (516758316636098650357606581001579472045606800382955045408245264841044198585692450186364183035351766637781497438151182518114706256463091348609841) := rfl
  have hBridge2 : q11EdgeS001G025082E0LogP5 = N3.frac (7048046348791918447059144451941327711601869621907478603649089466644020321321342834491837324514023515398392080649) (576863280922381386081475637002478476637220634119936042558324073429146375557920295180091400981611156029118497985081207049) := rfl
  have hBridge3 : q11EdgeS001G025082E0LogY = N3.frac (-153040675923) (946470951853) := rfl
  have hInt4 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153040675923 : Int) * (-153040675923 : Int) * (895807262701523844133609 : Int) = (23421448486968711901929 : Int) * 946470951853 * 946470951853 := rfl
  have hBridge8 : (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) = N3.frac (23421448486968711901929) (895807262701523844133609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E0LogY ^ 2) = (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) := pow_two q11EdgeS001G025082E0LogY
  have hBridge10 : (q11EdgeS001G025082E0LogY ^ 2) = N3.frac (23421448486968711901929) (895807262701523844133609) := hBridge9.trans hBridge8
  have hInt11 : (576863280922381386081475637002478476637220634119936042558324073429146375557920295180091400981611156029118497985081207049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (516758316636098650357606581001579472045606800382955045408245264841044198585692450186364183035351766637781497438151182518114706256463091348609841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7048046348791918447059144451941327711601869621907478603649089466644020321321342834491837324514023515398392080649 : Int) * (23421448486968711901929 : Int) * (516758316636098650357606581001579472045606800382955045408245264841044198585692450186364183035351766637781497438151182518114706256463091348609841 : Int) = (165075454491997832624330833406691833610519085794617627494184642286817919872706807780657915611178110347351718379384717958007944346671921 : Int) * 576863280922381386081475637002478476637220634119936042558324073429146375557920295180091400981611156029118497985081207049 * 895807262701523844133609 := rfl
  have hBridge15 : (q11EdgeS001G025082E0LogP5 * (q11EdgeS001G025082E0LogY ^ 2)) = N3.frac (165075454491997832624330833406691833610519085794617627494184642286817919872706807780657915611178110347351718379384717958007944346671921) (516758316636098650357606581001579472045606800382955045408245264841044198585692450186364183035351766637781497438151182518114706256463091348609841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (516758316636098650357606581001579472045606800382955045408245264841044198585692450186364183035351766637781497438151182518114706256463091348609841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (516758316636098650357606581001579472045606800382955045408245264841044198585692450186364183035351766637781497438151182518114706256463091348609841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (165075454491997832624330833406691833610519085794617627494184642286817919872706807780657915611178110347351718379384717958007944346671921 : Int) * 516758316636098650357606581001579472045606800382955045408245264841044198585692450186364183035351766637781497438151182518114706256463091348609841 = (165075454491997832624330833406691833610519085794617627494184642286817919872706807780657915611178110347351718379384717958007944346671921 : Int) * 516758316636098650357606581001579472045606800382955045408245264841044198585692450186364183035351766637781497438151182518114706256463091348609841 := rfl
  have hBridge19 : (q11EdgeS001G025082E0LogP5 * (q11EdgeS001G025082E0LogY ^ 2)) = q11EdgeS001G025082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E0LogY ^ 2) 5 q11EdgeS001G025082E0LogP5 q11EdgeS001G025082E0LogP6 q11EdgeS001G025082E0LogP5_exact hBridge19
def q11EdgeS001G025082E0LogPositive : QI := ⟨((963824099137 : Rat) / 549755813888), ((963824099255 : Rat) / 549755813888)⟩
theorem q11EdgeS001G025082E0LogPositive_exact : logPos q11EdgeS001G025082E0LogArgument q11EdgeS001G025082E0LogK = q11EdgeS001G025082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G025082E0LogArgument q11EdgeS001G025082E0LogK q11EdgeS001G025082E0LogDown q11EdgeS001G025082E0LogUp q11EdgeS001G025082E0LogY q11EdgeS001G025082E0LogH0 q11EdgeS001G025082E0LogP6 q11EdgeS001G025082E0LogPositive
    q11EdgeS001G025082E0LogDown_exact q11EdgeS001G025082E0LogUp_exact q11EdgeS001G025082E0LogY_exact q11EdgeS001G025082E0LogH0_exact q11EdgeS001G025082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082E0LogDown = N3.frac (396715137965) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G025082E0LogUp = N3.frac (793430275931) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G025082E0LogY = N3.frac (-153040675923) (946470951853) := rfl
  have hBridge7 : q11EdgeS001G025082E0LogH0 = N3.frac (32008412579933090395232692667419930122467731911719589163242164985305028912599058564046878045888767016403565358756497513524) (31727480450730976234481160035136316215047134876596482340707824038603050655685616234905027053988613581601517389179466387695) := rfl
  have hBridge8 : q11EdgeS001G025082E0LogP6 = N3.frac (165075454491997832624330833406691833610519085794617627494184642286817919872706807780657915611178110347351718379384717958007944346671921) (516758316636098650357606581001579472045606800382955045408245264841044198585692450186364183035351766637781497438151182518114706256463091348609841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (396715137965 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396715137964 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G025082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (946470951853 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946470951852 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-153040675923 : Int) * 1 < (0 : Int) * 946470951853 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153040675922 rfl
  have hBridge16 : q11EdgeS001G025082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G025082E0LogY) = N3.frac (153040675923) (946470951853) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-153040675923) (946470951853))
  have hInt18 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31727480450730976234481160035136316215047134876596482340707824038603050655685616234905027053988613581601517389179466387695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30029138622100796546281305258051092132663659987912746334001239667581063970516340964171430998843319516802191651485820994604306176648835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-153040675923 : Int) * (32008412579933090395232692667419930122467731911719589163242164985305028912599058564046878045888767016403565358756497513524 : Int) * (30029138622100796546281305258051092132663659987912746334001239667581063970516340964171430998843319516802191651485820994604306176648835 : Int) = (-4898589096455216420200670502689271946423889860526322890782446915484964987115217613335196002400766315463469671051202366237781793682652 : Int) * 946470951853 * 31727480450730976234481160035136316215047134876596482340707824038603050655685616234905027053988613581601517389179466387695 := rfl
  have hBridge22 : (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogH0) = N3.frac (-4898589096455216420200670502689271946423889860526322890782446915484964987115217613335196002400766315463469671051202366237781793682652) (30029138622100796546281305258051092132663659987912746334001239667581063970516340964171430998843319516802191651485820994604306176648835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30029138622100796546281305258051092132663659987912746334001239667581063970516340964171430998843319516802191651485820994604306176648835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30029138622100796546281305258051092132663659987912746334001239667581063970516340964171430998843319516802191651485820994604306176648835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4898589096455216420200670502689271946423889860526322890782446915484964987115217613335196002400766315463469671051202366237781793682652 : Int) * (30029138622100796546281305258051092132663659987912746334001239667581063970516340964171430998843319516802191651485820994604306176648835 : Int) = (-9797178192910432840401341005378543892847779721052645781564893830969929974230435226670392004801532630926939342102404732475563587365304 : Int) * 1 * 30029138622100796546281305258051092132663659987912746334001239667581063970516340964171430998843319516802191651485820994604306176648835 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogH0)) = N3.frac (-9797178192910432840401341005378543892847779721052645781564893830969929974230435226670392004801532630926939342102404732475563587365304) (30029138622100796546281305258051092132663659987912746334001239667581063970516340964171430998843319516802191651485820994604306176648835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (516758316636098650357606581001579472045606800382955045408245264841044198585692450186364183035351766637781497438151182518114706256463091348609841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (489096735824522254624372539559461869003430673385425226744450732788583177377843889715003895558776101318346183352518630714437559445592116401881645659592985373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153040675923 : Int) * (165075454491997832624330833406691833610519085794617627494184642286817919872706807780657915611178110347351718379384717958007944346671921 : Int) * (489096735824522254624372539559461869003430673385425226744450732788583177377843889715003895558776101318346183352518630714437559445592116401881645659592985373 : Int) = (25263259133751774899478611680130026967118090412900309267040646407340582890147903982355522930774991661900587293796579385150252133418437425364858083 : Int) * 946470951853 * 516758316636098650357606581001579472045606800382955045408245264841044198585692450186364183035351766637781497438151182518114706256463091348609841 := rfl
  have hBridge32 : ((-q11EdgeS001G025082E0LogY) * q11EdgeS001G025082E0LogP6) = N3.frac (25263259133751774899478611680130026967118090412900309267040646407340582890147903982355522930774991661900587293796579385150252133418437425364858083) (489096735824522254624372539559461869003430673385425226744450732788583177377843889715003895558776101318346183352518630714437559445592116401881645659592985373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (946470951853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-153040675923 : Int) * (-153040675923 : Int) * (895807262701523844133609 : Int) = (23421448486968711901929 : Int) * 946470951853 * 946470951853 := rfl
  have hBridge37 : (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) = N3.frac (23421448486968711901929) (895807262701523844133609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G025082E0LogY ^ 2) = (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogY) := pow_two q11EdgeS001G025082E0LogY
  have hBridge39 : (q11EdgeS001G025082E0LogY ^ 2) = N3.frac (23421448486968711901929) (895807262701523844133609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 895807262701523844133609 - (23421448486968711901929 : Int) * 1) * (895807262701523844133609 : Int) = (872385814214555132231680 : Int) * 1 * 895807262701523844133609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G025082E0LogY ^ 2)) = N3.frac (872385814214555132231680) (895807262701523844133609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (489096735824522254624372539559461869003430673385425226744450732788583177377843889715003895558776101318346183352518630714437559445592116401881645659592985373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (895807262701523844133609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (476308991763693592598987100305240439388339671713228754130335305174283146156506702171090858397905397787136800744057326748413406059326453111925850292313128960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (872385814214555132231680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (25263259133751774899478611680130026967118090412900309267040646407340582890147903982355522930774991661900587293796579385150252133418437425364858083 : Int) * 895807262701523844133609 * (476308991763693592598987100305240439388339671713228754130335305174283146156506702171090858397905397787136800744057326748413406059326453111925850292313128960 : Int) = (25263259133751774899478611680130026967118090412900309267040646407340582890147903982355522930774991661900587293796579385150252133418437425364858083 : Int) * 489096735824522254624372539559461869003430673385425226744450732788583177377843889715003895558776101318346183352518630714437559445592116401881645659592985373 * (872385814214555132231680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G025082E0LogY) * q11EdgeS001G025082E0LogP6) / ((1 : Rat) - (q11EdgeS001G025082E0LogY ^ 2))) = N3.frac (25263259133751774899478611680130026967118090412900309267040646407340582890147903982355522930774991661900587293796579385150252133418437425364858083) (476308991763693592598987100305240439388339671713228754130335305174283146156506702171090858397905397787136800744057326748413406059326453111925850292313128960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (476308991763693592598987100305240439388339671713228754130335305174283146156506702171090858397905397787136800744057326748413406059326453111925850292313128960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (238154495881846796299493550152620219694169835856614377065167652587141573078253351085545429198952698893568400372028663374206703029663226555962925146156564480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (25263259133751774899478611680130026967118090412900309267040646407340582890147903982355522930774991661900587293796579385150252133418437425364858083 : Int) * (238154495881846796299493550152620219694169835856614377065167652587141573078253351085545429198952698893568400372028663374206703029663226555962925146156564480 : Int) = (25263259133751774899478611680130026967118090412900309267040646407340582890147903982355522930774991661900587293796579385150252133418437425364858083 : Int) * 1 * 476308991763693592598987100305240439388339671713228754130335305174283146156506702171090858397905397787136800744057326748413406059326453111925850292313128960 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G025082E0LogY) * q11EdgeS001G025082E0LogP6) / ((1 : Rat) - (q11EdgeS001G025082E0LogY ^ 2)))) = N3.frac (25263259133751774899478611680130026967118090412900309267040646407340582890147903982355522930774991661900587293796579385150252133418437425364858083) (238154495881846796299493550152620219694169835856614377065167652587141573078253351085545429198952698893568400372028663374206703029663226555962925146156564480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G025082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G025082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G025082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G025082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((793430275931 : Int) * 549755813888 - (396715137965 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G025082E0LogUp - q11EdgeS001G025082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (793430275930 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (396715137965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (793430275930 : Int) = (1 : Int) * 1099511627776 * (396715137965 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G025082E0LogUp - q11EdgeS001G025082E0LogDown) / q11EdgeS001G025082E0LogDown) = N3.frac (1) (793430275930) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (30029138622100796546281305258051092132663659987912746334001239667581063970516340964171430998843319516802191651485820994604306176648835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (238154495881846796299493550152620219694169835856614377065167652587141573078253351085545429198952698893568400372028663374206703029663226555962925146156564480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (523939890940062951858885810335764483327173638884551629543368835691711460772157372388199944237695937565850480818463059423254746665259098423118435321544441856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9797178192910432840401341005378543892847779721052645781564893830969929974230435226670392004801532630926939342102404732475563587365304 : Int) * 238154495881846796299493550152620219694169835856614377065167652587141573078253351085545429198952698893568400372028663374206703029663226555962925146156564480 - (25263259133751774899478611680130026967118090412900309267040646407340582890147903982355522930774991661900587293796579385150252133418437425364858083 : Int) * 30029138622100796546281305258051092132663659987912746334001239667581063970516340964171430998843319516802191651485820994604306176648835) * (523939890940062951858885810335764483327173638884551629543368835691711460772157372388199944237695937565850480818463059423254746665259098423118435321544441856 : Int) = (-170938385552124206999115616491886408195224618709000911109510746366302556240843499862405497635448151709218850448019025180993968386219458815099580413021120397 : Int) * 30029138622100796546281305258051092132663659987912746334001239667581063970516340964171430998843319516802191651485820994604306176648835 * 238154495881846796299493550152620219694169835856614377065167652587141573078253351085545429198952698893568400372028663374206703029663226555962925146156564480 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082E0LogY) * q11EdgeS001G025082E0LogP6) / ((1 : Rat) - (q11EdgeS001G025082E0LogY ^ 2))))) = N3.frac (-170938385552124206999115616491886408195224618709000911109510746366302556240843499862405497635448151709218850448019025180993968386219458815099580413021120397) (523939890940062951858885810335764483327173638884551629543368835691711460772157372388199944237695937565850480818463059423254746665259098423118435321544441856) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G025082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (523939890940062951858885810335764483327173638884551629543368835691711460772157372388199944237695937565850480818463059423254746665259098423118435321544441856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (249834008665114856652682213943369142211520022814060034534153383108001451860502897447681400412414521010327568444472818099620221455220746242102830563328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-170938385552124206999115616491886408195224618709000911109510746366302556240843499862405497635448151709218850448019025180993968386219458815099580413021120397 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 523939890940062951858885810335764483327173638884551629543368835691711460772157372388199944237695937565850480818463059423254746665259098423118435321544441856) * (249834008665114856652682213943369142211520022814060034534153383108001451860502897447681400412414521010327568444472818099620221455220746242102830563328000000000000000000000 : Int) = (438005442148134898355627112091593826894726237113053872225546787715147281813007467781028091955034897232996711092609616958221415270382545170287492135727012687186437313138703 : Int) * 523939890940062951858885810335764483327173638884551629543368835691711460772157372388199944237695937565850480818463059423254746665259098423118435321544441856 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082E0LogY) * q11EdgeS001G025082E0LogP6) / ((1 : Rat) - (q11EdgeS001G025082E0LogY ^ 2))))) + ((q11EdgeS001G025082E0LogK : Rat) * L2.lo)) = N3.frac (438005442148134898355627112091593826894726237113053872225546787715147281813007467781028091955034897232996711092609616958221415270382545170287492135727012687186437313138703) (249834008665114856652682213943369142211520022814060034534153383108001451860502897447681400412414521010327568444472818099620221455220746242102830563328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (30029138622100796546281305258051092132663659987912746334001239667581063970516340964171430998843319516802191651485820994604306176648835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (238154495881846796299493550152620219694169835856614377065167652587141573078253351085545429198952698893568400372028663374206703029663226555962925146156564480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2619699454700314759294429051678822416635868194422758147716844178458557303860786861940999721188479687829252404092315297116273733326295492115592176607722209280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9797178192910432840401341005378543892847779721052645781564893830969929974230435226670392004801532630926939342102404732475563587365304 : Int) * 238154495881846796299493550152620219694169835856614377065167652587141573078253351085545429198952698893568400372028663374206703029663226555962925146156564480 + (25263259133751774899478611680130026967118090412900309267040646407340582890147903982355522930774991661900587293796579385150252133418437425364858083 : Int) * 30029138622100796546281305258051092132663659987912746334001239667581063970516340964171430998843319516802191651485820994604306176648835) * (2619699454700314759294429051678822416635868194422758147716844178458557303860786861940999721188479687829252404092315297116273733326295492115592176607722209280 : Int) = (-854691927204829334053039034670902584013262500268406566463746927956618560242724675728773600565419254069044435678282205441445095457791747140292278707078724159 : Int) * 30029138622100796546281305258051092132663659987912746334001239667581063970516340964171430998843319516802191651485820994604306176648835 * 238154495881846796299493550152620219694169835856614377065167652587141573078253351085545429198952698893568400372028663374206703029663226555962925146156564480 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082E0LogY) * q11EdgeS001G025082E0LogP6) / ((1 : Rat) - (q11EdgeS001G025082E0LogY ^ 2))))) = N3.frac (-854691927204829334053039034670902584013262500268406566463746927956618560242724675728773600565419254069044435678282205441445095457791747140292278707078724159) (2619699454700314759294429051678822416635868194422758147716844178458557303860786861940999721188479687829252404092315297116273733326295492115592176607722209280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2619699454700314759294429051678822416635868194422758147716844178458557303860786861940999721188479687829252404092315297116273733326295492115592176607722209280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (793430275930 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2619699454700314759294429051678822416635868194422758147716844178458557303860786861940999721188479687829252404092315297116273733326295492115592176607722209280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-854691927204829334053039034670902584013262500268406566463746927956618560242724675728773600565419254069044435678282205441445095457791747140292278707078724159 : Int) * 793430275930 + (1 : Int) * 2619699454700314759294429051678822416635868194422758147716844178458557303860786861940999721188479687829252404092315297116273733326295492115592176607722209280) * (2619699454700314759294429051678822416635868194422758147716844178458557303860786861940999721188479687829252404092315297116273733326295492115592176607722209280 : Int) = (-854691927201527595344329315016967788326874729864390609650543753535982932282514280050507959792946898129779087296771960688952146184715633540561653549920320063 : Int) * 2619699454700314759294429051678822416635868194422758147716844178458557303860786861940999721188479687829252404092315297116273733326295492115592176607722209280 * 793430275930 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082E0LogY) * q11EdgeS001G025082E0LogP6) / ((1 : Rat) - (q11EdgeS001G025082E0LogY ^ 2))))) + ((q11EdgeS001G025082E0LogUp - q11EdgeS001G025082E0LogDown) / q11EdgeS001G025082E0LogDown)) = N3.frac (-854691927201527595344329315016967788326874729864390609650543753535982932282514280050507959792946898129779087296771960688952146184715633540561653549920320063) (2619699454700314759294429051678822416635868194422758147716844178458557303860786861940999721188479687829252404092315297116273733326295492115592176607722209280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G025082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2619699454700314759294429051678822416635868194422758147716844178458557303860786861940999721188479687829252404092315297116273733326295492115592176607722209280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (249834008665114856652682213943369142211520022814060034534153383108001451860502897447681400412414521010327568444472818099620221455220746242102830563328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-854691927201527595344329315016967788326874729864390609650543753535982932282514280050507959792946898129779087296771960688952146184715633540561653549920320063 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2619699454700314759294429051678822416635868194422758147716844178458557303860786861940999721188479687829252404092315297116273733326295492115592176607722209280) * (249834008665114856652682213943369142211520022814060034534153383108001451860502897447681400412414521010327568444472818099620221455220746242102830563328000000000000000000000 : Int) = (438005442201454203743038979787074669192006706133482569158045489085271919737664693561219055728369040013504577390034753932508968386099346472843059849956993956865199418109937 : Int) * 2619699454700314759294429051678822416635868194422758147716844178458557303860786861940999721188479687829252404092315297116273733326295492115592176607722209280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082E0LogY) * q11EdgeS001G025082E0LogP6) / ((1 : Rat) - (q11EdgeS001G025082E0LogY ^ 2))))) + ((q11EdgeS001G025082E0LogUp - q11EdgeS001G025082E0LogDown) / q11EdgeS001G025082E0LogDown)) + ((q11EdgeS001G025082E0LogK : Rat) * L2.hi)) = N3.frac (438005442201454203743038979787074669192006706133482569158045489085271919737664693561219055728369040013504577390034753932508968386099346472843059849956993956865199418109937) (249834008665114856652682213943369142211520022814060034534153383108001451860502897447681400412414521010327568444472818099620221455220746242102830563328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (249834008665114856652682213943369142211520022814060034534153383108001451860502897447681400412414521010327568444472818099620221455220746242102830563328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1927648198274 : Int) * 249834008665114856652682213943369142211520022814060034534153383108001451860502897447681400412414521010327568444472818099620221455220746242102830563328000000000000000000000 ≤ (438005442148134898355627112091593826894726237113053872225546787715147281813007467781028091955034897232996711092609616958221415270382545170287492135727012687186437313138703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162842949615219447685412961928160573671005104459876506228842605927085901382427432491818087944436693350150801945625557947625537865370051611286787566291587759319167195414528 rfl
  have hInt115 : (438005442148134898355627112091593826894726237113053872225546787715147281813007467781028091955034897232996711092609616958221415270382545170287492135727012687186437313138703 : Int) * 1099511627776 < ((1927648198274 : Int)+1) * 249834008665114856652682213943369142211520022814060034534153383108001451860502897447681400412414521010327568444472818099620221455220746242102830563328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86991059049895408967269252015208568540514918354183528305310777180915550478075464955863312467977827660176766498847260151994683589850694630816042997036412240680832804585471 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082E0LogY) * q11EdgeS001G025082E0LogP6) / ((1 : Rat) - (q11EdgeS001G025082E0LogY ^ 2))))) + ((q11EdgeS001G025082E0LogK : Rat) * L2.lo))) = N3.frac (1927648198274) 1099511627776 := root129_rdn_cert (1927648198274 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (249834008665114856652682213943369142211520022814060034534153383108001451860502897447681400412414521010327568444472818099620221455220746242102830563328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1927648198510 : Int)-1) * 249834008665114856652682213943369142211520022814060034534153383108001451860502897447681400412414521010327568444472818099620221455220746242102830563328000000000000000000000 < (438005442201454203743038979787074669192006706133482569158045489085271919737664693561219055728369040013504577390034753932508968386099346472843059849956993956865199418109937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77047171712097083903583478542811944628096504749993529174659676089233478582364686831559422380827012577654729593184288694714185093324010881919909430698542412904844190810111 rfl
  have hInt119 : (438005442201454203743038979787074669192006706133482569158045489085271919737664693561219055728369040013504577390034753932508968386099346472843059849956993956865199418109937 : Int) * 1099511627776 ≤ (1927648198510 : Int) * 249834008665114856652682213943369142211520022814060034534153383108001451860502897447681400412414521010327568444472818099620221455220746242102830563328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172786836953017772749098735400557197583423518064066505359493707018767973278138210616121978031587508432672838851288529404906036361896735360182921132629457587095155809189888 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082E0LogY) * q11EdgeS001G025082E0LogP6) / ((1 : Rat) - (q11EdgeS001G025082E0LogY ^ 2))))) + ((q11EdgeS001G025082E0LogUp - q11EdgeS001G025082E0LogDown) / q11EdgeS001G025082E0LogDown)) + ((q11EdgeS001G025082E0LogK : Rat) * L2.hi))) = N3.frac (1927648198510) 1099511627776 := root129_rup_cert (1927648198510 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G025082E0LogPositive.lo = N3.frac (963824099137) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G025082E0LogPositive.hi = N3.frac (963824099255) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1927648198274 : Int) * 549755813888 = (963824099137 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082E0LogY) * q11EdgeS001G025082E0LogP6) / ((1 : Rat) - (q11EdgeS001G025082E0LogY ^ 2))))) + ((q11EdgeS001G025082E0LogK : Rat) * L2.lo))) = q11EdgeS001G025082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1927648198510 : Int) * 549755813888 = (963824099255 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G025082E0LogY * q11EdgeS001G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082E0LogY) * q11EdgeS001G025082E0LogP6) / ((1 : Rat) - (q11EdgeS001G025082E0LogY ^ 2))))) + ((q11EdgeS001G025082E0LogUp - q11EdgeS001G025082E0LogDown) / q11EdgeS001G025082E0LogDown)) + ((q11EdgeS001G025082E0LogK : Rat) * L2.hi))) = q11EdgeS001G025082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G025082E0LogValue : QI := ⟨((963824099137 : Rat) / 549755813888), ((963824099255 : Rat) / 549755813888)⟩
theorem q11EdgeS001G025082E0LogValue_exact : logI q11EdgeS001G025082E0LogArgument = q11EdgeS001G025082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G025082E0LogArgument q11EdgeS001G025082E0LogK q11EdgeS001G025082E0LogPositive q11EdgeS001G025082E0LogValue q11EdgeS001G025082E0LogK_exact q11EdgeS001G025082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082E0LogArgument = N3.frac (9065923714480598595942961792657196929306241) (1570410287297381224857460033634556025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570410287297381224857460033634556025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570410287297381224857460033634556024999999 rfl
  have hInt7 : (0 : Int) * 1570410287297381224857460033634556025000000 < (9065923714480598595942961792657196929306241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9065923714480598595942961792657196929306240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G025082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082E0LogPositive.lo = N3.frac (963824099137) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G025082E0LogPositive.hi = N3.frac (963824099255) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G025082E0LogValue.lo = N3.frac (963824099137) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G025082E0LogValue.hi = N3.frac (963824099255) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (963824099137 : Int) * 549755813888 = (963824099137 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G025082E0LogPositive.lo = q11EdgeS001G025082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (963824099255 : Int) * 549755813888 = (963824099255 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G025082E0LogPositive.hi = q11EdgeS001G025082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G025082E0AtanMagnitude : Rat := ((3007525349919729131329 : Rat) / 143927009525000000000)
def q11EdgeS001G025082E0AtanReduced : Rat := ((143927009525000000000 : Rat) / 3007525349919729131329)
def q11EdgeS001G025082E0AtanRatio : Rat := ((143927009525000000000 : Rat) / 3007525349919729131329)
def q11EdgeS001G025082E0AtanDown : Rat := ((52617817677 : Rat) / 1099511627776)
def q11EdgeS001G025082E0AtanUp : Rat := ((26308908839 : Rat) / 549755813888)
def q11EdgeS001G025082E0AtanIndex : Nat := 0
theorem q11EdgeS001G025082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G025082E0AtanArgument = q11EdgeS001G025082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G025082E0AtanArgument = N3.frac (3007525349919729131329) (143927009525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (0 : Int) * 143927009525000000000 ≤ (3007525349919729131329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007525349919729131329 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G025082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G025082E0AtanMagnitude = N3.frac (3007525349919729131329) (143927009525000000000) := rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007525349919729131329 : Int) * 143927009525000000000 = (3007525349919729131329 : Int) * 143927009525000000000 := rfl
  have hBridge11 : q11EdgeS001G025082E0AtanArgument = q11EdgeS001G025082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G025082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G025082E0AtanMagnitude = q11EdgeS001G025082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G025082E0AtanMagnitude = N3.frac (3007525349919729131329) (143927009525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (1 : Int) * 143927009525000000000 < (3007525349919729131329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2863598340394729131328 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G025082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007525349919729131329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007525349919729131329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 143927009525000000000 * (3007525349919729131329 : Int) = (143927009525000000000 : Int) * 1 * (3007525349919729131329 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G025082E0AtanMagnitude) = N3.frac (143927009525000000000) (3007525349919729131329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G025082E0AtanReduced = N3.frac (143927009525000000000) (3007525349919729131329) := rfl
  have hInt14 : (3007525349919729131329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007525349919729131329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (143927009525000000000 : Int) * 3007525349919729131329 = (143927009525000000000 : Int) * 3007525349919729131329 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G025082E0AtanMagnitude) = q11EdgeS001G025082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G025082E0AtanIndex_exact : atIdx q11EdgeS001G025082E0AtanReduced = q11EdgeS001G025082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G025082E0AtanReduced = N3.frac (143927009525000000000) (3007525349919729131329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007525349919729131329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007525349919729131328 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (143927009525000000000 : Int) * 8 < (1 : Int) * 3007525349919729131329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1856109273719729131328 rfl
  have hBridge13 : q11EdgeS001G025082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G025082E0AtanIndex]
theorem q11EdgeS001G025082E0AtanRatio_exact : (q11EdgeS001G025082E0AtanReduced - (q11EdgeS001G025082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G025082E0AtanReduced * ((q11EdgeS001G025082E0AtanIndex : Rat) / 4)) = q11EdgeS001G025082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G025082E0AtanReduced = N3.frac (143927009525000000000) (3007525349919729131329) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G025082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G025082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G025082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G025082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007525349919729131329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007525349919729131329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((143927009525000000000 : Int) * 1 - (0 : Int) * 3007525349919729131329) * (3007525349919729131329 : Int) = (143927009525000000000 : Int) * 3007525349919729131329 * 1 := rfl
  have hBridge16 : (q11EdgeS001G025082E0AtanReduced - ((q11EdgeS001G025082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (143927009525000000000) (3007525349919729131329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007525349919729131329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143927009525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007525349919729131329 * 1 := rfl
  have hBridge22 : (q11EdgeS001G025082E0AtanReduced * ((q11EdgeS001G025082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G025082E0AtanReduced * ((q11EdgeS001G025082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007525349919729131329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007525349919729131329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (143927009525000000000 : Int) * 1 * (3007525349919729131329 : Int) = (143927009525000000000 : Int) * 3007525349919729131329 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082E0AtanReduced - ((q11EdgeS001G025082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082E0AtanReduced * ((q11EdgeS001G025082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (143927009525000000000) (3007525349919729131329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G025082E0AtanRatio = N3.frac (143927009525000000000) (3007525349919729131329) := rfl
  have hInt35 : (3007525349919729131329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007525349919729131329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (143927009525000000000 : Int) * 3007525349919729131329 = (143927009525000000000 : Int) * 3007525349919729131329 := rfl
  have hBridge38 : ((q11EdgeS001G025082E0AtanReduced - ((q11EdgeS001G025082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082E0AtanReduced * ((q11EdgeS001G025082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G025082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G025082E0AtanDown_exact : rdn q11EdgeS001G025082E0AtanRatio = q11EdgeS001G025082E0AtanDown := by
  have hBridge1 : q11EdgeS001G025082E0AtanRatio = N3.frac (143927009525000000000) (3007525349919729131329) := rfl
  have hInt2 : 0 < (3007525349919729131329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52617817677 : Int) * 3007525349919729131329 ≤ (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2732672548905089297267 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 < ((52617817677 : Int)+1) * 3007525349919729131329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274852801014639834061 rfl
  have hBridge5 : (rdn q11EdgeS001G025082E0AtanRatio) = N3.frac (52617817677) 1099511627776 := root129_rdn_cert (52617817677 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082E0AtanDown = N3.frac (52617817677) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52617817677 : Int) * 1099511627776 = (52617817677 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G025082E0AtanRatio) = q11EdgeS001G025082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G025082E0AtanUp_exact : rup q11EdgeS001G025082E0AtanRatio = q11EdgeS001G025082E0AtanUp := by
  have hBridge1 : q11EdgeS001G025082E0AtanRatio = N3.frac (143927009525000000000) (3007525349919729131329) := rfl
  have hInt2 : 0 < (3007525349919729131329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52617817678 : Int)-1) * 3007525349919729131329 < (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2732672548905089297266 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 ≤ (52617817678 : Int) * 3007525349919729131329 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274852801014639834062 rfl
  have hBridge5 : (rup q11EdgeS001G025082E0AtanRatio) = N3.frac (52617817678) 1099511627776 := root129_rup_cert (52617817678 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082E0AtanUp = N3.frac (26308908839) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52617817678 : Int) * 549755813888 = (26308908839 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G025082E0AtanRatio) = q11EdgeS001G025082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G025082E0AtanH0 : Rat := ((993408310660680650725792509212501930075362636454382913511651451069422952345896433497058664528739090973167000391377514278917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G025082E0AtanH1 : Rat := ((821226858811728918413608590637990255373906854274267483484357190136351348724236520472185139353937801 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G025082E0AtanH2 : Rat := ((135825069628266264014842524864259172333389814197493807096609786064665839157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G025082E0AtanH3 : Rat := ((16047935590292111159877910951965108576798984529911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G025082E0AtanH4 : Rat := ((13273266303127110798680975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G025082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082E0AtanP1 : Rat := ((2768634737090013676329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G025082E0AtanP2 : Rat := ((7665338307421489151187190542872261974916241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G025082E0AtanP3 : Rat := ((21222521909473905045602023149468180973134281085465821834259359289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G025082E0AtanP4 : Rat := ((58757411367223340122337825496542249415145828409342845578864746067670025043478965570081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G025082E0AtanP5 : Rat := ((162677810172782173308609480415997541405930112202276583760844968809163143884839824571592304262642006100312649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G025082E0AtanP6 : Rat := ((450395436198099924707373746760874360442280393403303689002935858904315160625632777792902624602420280248736251125401099292790585521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G025082E0AtanH6_exact : hsum (-q11EdgeS001G025082E0AtanDown ^ 2) 6 0 = q11EdgeS001G025082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G025082E0AtanDown = N3.frac (52617817677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52617817677 : Int) * (52617817677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2768634737090013676329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E0AtanDown ^ 2) = (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) := pow_two q11EdgeS001G025082E0AtanDown
  have hBridge8 : (q11EdgeS001G025082E0AtanDown ^ 2) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082E0AtanDown ^ 2)) = N3.frac (-2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G025082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G025082E0AtanH5_exact : hsum (-q11EdgeS001G025082E0AtanDown ^ 2) 5 1 = q11EdgeS001G025082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G025082E0AtanDown = N3.frac (52617817677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52617817677 : Int) * (52617817677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2768634737090013676329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E0AtanDown ^ 2) = (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) := pow_two q11EdgeS001G025082E0AtanDown
  have hBridge8 : (q11EdgeS001G025082E0AtanDown ^ 2) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082E0AtanDown ^ 2)) = N3.frac (-2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2768634737090013676329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082E0AtanDown ^ 2)) * q11EdgeS001G025082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082E0AtanDown ^ 2)) * q11EdgeS001G025082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082E0AtanDown ^ 2)) * q11EdgeS001G025082E0AtanH6)) = q11EdgeS001G025082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082E0AtanDown ^ 2) 5 0 q11EdgeS001G025082E0AtanH6 q11EdgeS001G025082E0AtanH5 q11EdgeS001G025082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_98e46cba2cac91e2 : q11EdgeS001G025082E0AtanH4 = N3.frac (13273266303127110798680975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G025082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E0AtanH4_exact : hsum (-q11EdgeS001G025082E0AtanDown ^ 2) 4 2 = q11EdgeS001G025082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G025082E0AtanDown = N3.frac (52617817677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52617817677 : Int) * (52617817677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2768634737090013676329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E0AtanDown ^ 2) = (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) := pow_two q11EdgeS001G025082E0AtanDown
  have hBridge8 : (q11EdgeS001G025082E0AtanDown ^ 2) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082E0AtanDown ^ 2)) = N3.frac (-2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082E0AtanH4 = N3.frac (13273266303127110798680975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98e46cba2cac91e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2768634737090013676329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2768634737090013676329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082E0AtanDown ^ 2)) * q11EdgeS001G025082E0AtanH5) = N3.frac (-2768634737090013676329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2768634737090013676329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13273266303127110798680975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082E0AtanDown ^ 2)) * q11EdgeS001G025082E0AtanH5)) = N3.frac (13273266303127110798680975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13273266303127110798680975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13273266303127110798680975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082E0AtanDown ^ 2)) * q11EdgeS001G025082E0AtanH5)) = q11EdgeS001G025082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082E0AtanDown ^ 2) 4 1 q11EdgeS001G025082E0AtanH5 q11EdgeS001G025082E0AtanH4 q11EdgeS001G025082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ec0291c06cebb508 : q11EdgeS001G025082E0AtanH3 = N3.frac (16047935590292111159877910951965108576798984529911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G025082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E0AtanH3_exact : hsum (-q11EdgeS001G025082E0AtanDown ^ 2) 3 3 = q11EdgeS001G025082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G025082E0AtanDown = N3.frac (52617817677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52617817677 : Int) * (52617817677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2768634737090013676329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E0AtanDown ^ 2) = (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) := pow_two q11EdgeS001G025082E0AtanDown
  have hBridge8 : (q11EdgeS001G025082E0AtanDown ^ 2) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082E0AtanDown ^ 2)) = N3.frac (-2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082E0AtanH3 = N3.frac (16047935590292111159877910951965108576798984529911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ec0291c06cebb508
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082E0AtanH4 = N3.frac (13273266303127110798680975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98e46cba2cac91e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2768634737090013676329 : Int) * (13273266303127110798680975 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4083202906831562908946029702000662773753348975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082E0AtanDown ^ 2)) * q11EdgeS001G025082E0AtanH4) = N3.frac (-4083202906831562908946029702000662773753348975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4083202906831562908946029702000662773753348975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16047935590292111159877910951965108576798984529911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082E0AtanDown ^ 2)) * q11EdgeS001G025082E0AtanH4)) = N3.frac (16047935590292111159877910951965108576798984529911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16047935590292111159877910951965108576798984529911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16047935590292111159877910951965108576798984529911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082E0AtanDown ^ 2)) * q11EdgeS001G025082E0AtanH4)) = q11EdgeS001G025082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082E0AtanDown ^ 2) 3 2 q11EdgeS001G025082E0AtanH4 q11EdgeS001G025082E0AtanH3 q11EdgeS001G025082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a4247e43f78c4792 : q11EdgeS001G025082E0AtanH2 = N3.frac (135825069628266264014842524864259172333389814197493807096609786064665839157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G025082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E0AtanH2_exact : hsum (-q11EdgeS001G025082E0AtanDown ^ 2) 2 4 = q11EdgeS001G025082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G025082E0AtanDown = N3.frac (52617817677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52617817677 : Int) * (52617817677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2768634737090013676329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E0AtanDown ^ 2) = (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) := pow_two q11EdgeS001G025082E0AtanDown
  have hBridge8 : (q11EdgeS001G025082E0AtanDown ^ 2) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082E0AtanDown ^ 2)) = N3.frac (-2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082E0AtanH2 = N3.frac (135825069628266264014842524864259172333389814197493807096609786064665839157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a4247e43f78c4792
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082E0AtanH3 = N3.frac (16047935590292111159877910951965108576798984529911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ec0291c06cebb508
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2768634737090013676329 : Int) * (16047935590292111159877910951965108576798984529911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-44430871933865872614276538589110677065289172385770535750778286973176719 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082E0AtanDown ^ 2)) * q11EdgeS001G025082E0AtanH3) = N3.frac (-44430871933865872614276538589110677065289172385770535750778286973176719) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-44430871933865872614276538589110677065289172385770535750778286973176719 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135825069628266264014842524864259172333389814197493807096609786064665839157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082E0AtanDown ^ 2)) * q11EdgeS001G025082E0AtanH3)) = N3.frac (135825069628266264014842524864259172333389814197493807096609786064665839157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135825069628266264014842524864259172333389814197493807096609786064665839157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135825069628266264014842524864259172333389814197493807096609786064665839157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082E0AtanDown ^ 2)) * q11EdgeS001G025082E0AtanH3)) = q11EdgeS001G025082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082E0AtanDown ^ 2) 2 3 q11EdgeS001G025082E0AtanH3 q11EdgeS001G025082E0AtanH2 q11EdgeS001G025082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_36093e497ec7b101 : q11EdgeS001G025082E0AtanH1 = N3.frac (821226858811728918413608590637990255373906854274267483484357190136351348724236520472185139353937801) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G025082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E0AtanH1_exact : hsum (-q11EdgeS001G025082E0AtanDown ^ 2) 1 5 = q11EdgeS001G025082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G025082E0AtanDown = N3.frac (52617817677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52617817677 : Int) * (52617817677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2768634737090013676329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E0AtanDown ^ 2) = (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) := pow_two q11EdgeS001G025082E0AtanDown
  have hBridge8 : (q11EdgeS001G025082E0AtanDown ^ 2) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082E0AtanDown ^ 2)) = N3.frac (-2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082E0AtanH1 = N3.frac (821226858811728918413608590637990255373906854274267483484357190136351348724236520472185139353937801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36093e497ec7b101
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082E0AtanH2 = N3.frac (135825069628266264014842524864259172333389814197493807096609786064665839157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a4247e43f78c4792
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2768634737090013676329 : Int) * (135825069628266264014842524864259172333389814197493807096609786064665839157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-376050005940487769491588745762436249378128944347944315084609625067748567103363762218421372214653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082E0AtanDown ^ 2)) * q11EdgeS001G025082E0AtanH2) = N3.frac (-376050005940487769491588745762436249378128944347944315084609625067748567103363762218421372214653) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-376050005940487769491588745762436249378128944347944315084609625067748567103363762218421372214653 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821226858811728918413608590637990255373906854274267483484357190136351348724236520472185139353937801 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082E0AtanDown ^ 2)) * q11EdgeS001G025082E0AtanH2)) = N3.frac (821226858811728918413608590637990255373906854274267483484357190136351348724236520472185139353937801) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821226858811728918413608590637990255373906854274267483484357190136351348724236520472185139353937801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821226858811728918413608590637990255373906854274267483484357190136351348724236520472185139353937801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082E0AtanDown ^ 2)) * q11EdgeS001G025082E0AtanH2)) = q11EdgeS001G025082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082E0AtanDown ^ 2) 1 4 q11EdgeS001G025082E0AtanH2 q11EdgeS001G025082E0AtanH1 q11EdgeS001G025082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b97a6f4caf65294b : q11EdgeS001G025082E0AtanH0 = N3.frac (993408310660680650725792509212501930075362636454382913511651451069422952345896433497058664528739090973167000391377514278917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G025082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E0AtanH0_exact : hsum (-q11EdgeS001G025082E0AtanDown ^ 2) 0 6 = q11EdgeS001G025082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G025082E0AtanDown = N3.frac (52617817677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52617817677 : Int) * (52617817677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2768634737090013676329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082E0AtanDown ^ 2) = (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) := pow_two q11EdgeS001G025082E0AtanDown
  have hBridge8 : (q11EdgeS001G025082E0AtanDown ^ 2) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082E0AtanDown ^ 2)) = N3.frac (-2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082E0AtanH0 = N3.frac (993408310660680650725792509212501930075362636454382913511651451069422952345896433497058664528739090973167000391377514278917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b97a6f4caf65294b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082E0AtanH1 = N3.frac (821226858811728918413608590637990255373906854274267483484357190136351348724236520472185139353937801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36093e497ec7b101
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2768634737090013676329 : Int) * (821226858811728918413608590637990255373906854274267483484357190136351348724236520472185139353937801 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-757892402779156291736372008657641541574093784868138928152401198726382130587426435354796484113974129655720818130270670843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082E0AtanDown ^ 2)) * q11EdgeS001G025082E0AtanH1) = N3.frac (-757892402779156291736372008657641541574093784868138928152401198726382130587426435354796484113974129655720818130270670843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-757892402779156291736372008657641541574093784868138928152401198726382130587426435354796484113974129655720818130270670843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993408310660680650725792509212501930075362636454382913511651451069422952345896433497058664528739090973167000391377514278917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082E0AtanDown ^ 2)) * q11EdgeS001G025082E0AtanH1)) = N3.frac (993408310660680650725792509212501930075362636454382913511651451069422952345896433497058664528739090973167000391377514278917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993408310660680650725792509212501930075362636454382913511651451069422952345896433497058664528739090973167000391377514278917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993408310660680650725792509212501930075362636454382913511651451069422952345896433497058664528739090973167000391377514278917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082E0AtanDown ^ 2)) * q11EdgeS001G025082E0AtanH1)) = q11EdgeS001G025082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082E0AtanDown ^ 2) 0 5 q11EdgeS001G025082E0AtanH1 q11EdgeS001G025082E0AtanH0 q11EdgeS001G025082E0AtanH1_exact hBridge33
theorem q11EdgeS001G025082E0AtanP0_exact : (q11EdgeS001G025082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G025082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G025082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_739c0d08751b5438 : q11EdgeS001G025082E0AtanP1 = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G025082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E0AtanP1_exact : (q11EdgeS001G025082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G025082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G025082E0AtanP1 = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_739c0d08751b5438
  have hBridge2 : q11EdgeS001G025082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082E0AtanDown = N3.frac (52617817677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52617817677 : Int) * (52617817677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2768634737090013676329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E0AtanDown ^ 2) = (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) := pow_two q11EdgeS001G025082E0AtanDown
  have hBridge10 : (q11EdgeS001G025082E0AtanDown ^ 2) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2768634737090013676329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2768634737090013676329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082E0AtanP0 * (q11EdgeS001G025082E0AtanDown ^ 2)) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2768634737090013676329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2768634737090013676329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082E0AtanP0 * (q11EdgeS001G025082E0AtanDown ^ 2)) = q11EdgeS001G025082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E0AtanDown ^ 2) 0 q11EdgeS001G025082E0AtanP0 q11EdgeS001G025082E0AtanP1 q11EdgeS001G025082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_825eb416de2a340d : q11EdgeS001G025082E0AtanP2 = N3.frac (7665338307421489151187190542872261974916241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G025082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E0AtanP2_exact : (q11EdgeS001G025082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G025082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G025082E0AtanP2 = N3.frac (7665338307421489151187190542872261974916241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_825eb416de2a340d
  have hBridge2 : q11EdgeS001G025082E0AtanP1 = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_739c0d08751b5438
  have hBridge3 : q11EdgeS001G025082E0AtanDown = N3.frac (52617817677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52617817677 : Int) * (52617817677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2768634737090013676329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E0AtanDown ^ 2) = (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) := pow_two q11EdgeS001G025082E0AtanDown
  have hBridge10 : (q11EdgeS001G025082E0AtanDown ^ 2) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2768634737090013676329 : Int) * (2768634737090013676329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7665338307421489151187190542872261974916241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082E0AtanP1 * (q11EdgeS001G025082E0AtanDown ^ 2)) = N3.frac (7665338307421489151187190542872261974916241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7665338307421489151187190542872261974916241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7665338307421489151187190542872261974916241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082E0AtanP1 * (q11EdgeS001G025082E0AtanDown ^ 2)) = q11EdgeS001G025082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E0AtanDown ^ 2) 1 q11EdgeS001G025082E0AtanP1 q11EdgeS001G025082E0AtanP2 q11EdgeS001G025082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8fb4c1f52a80fdb3 : q11EdgeS001G025082E0AtanP3 = N3.frac (21222521909473905045602023149468180973134281085465821834259359289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G025082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E0AtanP3_exact : (q11EdgeS001G025082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G025082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G025082E0AtanP3 = N3.frac (21222521909473905045602023149468180973134281085465821834259359289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8fb4c1f52a80fdb3
  have hBridge2 : q11EdgeS001G025082E0AtanP2 = N3.frac (7665338307421489151187190542872261974916241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_825eb416de2a340d
  have hBridge3 : q11EdgeS001G025082E0AtanDown = N3.frac (52617817677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52617817677 : Int) * (52617817677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2768634737090013676329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E0AtanDown ^ 2) = (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) := pow_two q11EdgeS001G025082E0AtanDown
  have hBridge10 : (q11EdgeS001G025082E0AtanDown ^ 2) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7665338307421489151187190542872261974916241 : Int) * (2768634737090013676329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (21222521909473905045602023149468180973134281085465821834259359289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082E0AtanP2 * (q11EdgeS001G025082E0AtanDown ^ 2)) = N3.frac (21222521909473905045602023149468180973134281085465821834259359289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21222521909473905045602023149468180973134281085465821834259359289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (21222521909473905045602023149468180973134281085465821834259359289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082E0AtanP2 * (q11EdgeS001G025082E0AtanDown ^ 2)) = q11EdgeS001G025082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E0AtanDown ^ 2) 2 q11EdgeS001G025082E0AtanP2 q11EdgeS001G025082E0AtanP3 q11EdgeS001G025082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5e978ac684721046 : q11EdgeS001G025082E0AtanP4 = N3.frac (58757411367223340122337825496542249415145828409342845578864746067670025043478965570081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G025082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E0AtanP4_exact : (q11EdgeS001G025082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G025082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G025082E0AtanP4 = N3.frac (58757411367223340122337825496542249415145828409342845578864746067670025043478965570081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5e978ac684721046
  have hBridge2 : q11EdgeS001G025082E0AtanP3 = N3.frac (21222521909473905045602023149468180973134281085465821834259359289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8fb4c1f52a80fdb3
  have hBridge3 : q11EdgeS001G025082E0AtanDown = N3.frac (52617817677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52617817677 : Int) * (52617817677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2768634737090013676329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E0AtanDown ^ 2) = (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) := pow_two q11EdgeS001G025082E0AtanDown
  have hBridge10 : (q11EdgeS001G025082E0AtanDown ^ 2) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21222521909473905045602023149468180973134281085465821834259359289 : Int) * (2768634737090013676329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (58757411367223340122337825496542249415145828409342845578864746067670025043478965570081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082E0AtanP3 * (q11EdgeS001G025082E0AtanDown ^ 2)) = N3.frac (58757411367223340122337825496542249415145828409342845578864746067670025043478965570081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58757411367223340122337825496542249415145828409342845578864746067670025043478965570081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (58757411367223340122337825496542249415145828409342845578864746067670025043478965570081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082E0AtanP3 * (q11EdgeS001G025082E0AtanDown ^ 2)) = q11EdgeS001G025082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E0AtanDown ^ 2) 3 q11EdgeS001G025082E0AtanP3 q11EdgeS001G025082E0AtanP4 q11EdgeS001G025082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e340b1d5d592fcf8 : q11EdgeS001G025082E0AtanP5 = N3.frac (162677810172782173308609480415997541405930112202276583760844968809163143884839824571592304262642006100312649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G025082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E0AtanP5_exact : (q11EdgeS001G025082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G025082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G025082E0AtanP5 = N3.frac (162677810172782173308609480415997541405930112202276583760844968809163143884839824571592304262642006100312649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e340b1d5d592fcf8
  have hBridge2 : q11EdgeS001G025082E0AtanP4 = N3.frac (58757411367223340122337825496542249415145828409342845578864746067670025043478965570081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5e978ac684721046
  have hBridge3 : q11EdgeS001G025082E0AtanDown = N3.frac (52617817677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52617817677 : Int) * (52617817677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2768634737090013676329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E0AtanDown ^ 2) = (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) := pow_two q11EdgeS001G025082E0AtanDown
  have hBridge10 : (q11EdgeS001G025082E0AtanDown ^ 2) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58757411367223340122337825496542249415145828409342845578864746067670025043478965570081 : Int) * (2768634737090013676329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (162677810172782173308609480415997541405930112202276583760844968809163143884839824571592304262642006100312649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082E0AtanP4 * (q11EdgeS001G025082E0AtanDown ^ 2)) = N3.frac (162677810172782173308609480415997541405930112202276583760844968809163143884839824571592304262642006100312649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (162677810172782173308609480415997541405930112202276583760844968809163143884839824571592304262642006100312649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (162677810172782173308609480415997541405930112202276583760844968809163143884839824571592304262642006100312649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082E0AtanP4 * (q11EdgeS001G025082E0AtanDown ^ 2)) = q11EdgeS001G025082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E0AtanDown ^ 2) 4 q11EdgeS001G025082E0AtanP4 q11EdgeS001G025082E0AtanP5 q11EdgeS001G025082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7a1013fd6f655277 : q11EdgeS001G025082E0AtanP6 = N3.frac (450395436198099924707373746760874360442280393403303689002935858904315160625632777792902624602420280248736251125401099292790585521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G025082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E0AtanP6_exact : (q11EdgeS001G025082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G025082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G025082E0AtanP6 = N3.frac (450395436198099924707373746760874360442280393403303689002935858904315160625632777792902624602420280248736251125401099292790585521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7a1013fd6f655277
  have hBridge2 : q11EdgeS001G025082E0AtanP5 = N3.frac (162677810172782173308609480415997541405930112202276583760844968809163143884839824571592304262642006100312649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e340b1d5d592fcf8
  have hBridge3 : q11EdgeS001G025082E0AtanDown = N3.frac (52617817677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52617817677 : Int) * (52617817677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2768634737090013676329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082E0AtanDown ^ 2) = (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanDown) := pow_two q11EdgeS001G025082E0AtanDown
  have hBridge10 : (q11EdgeS001G025082E0AtanDown ^ 2) = N3.frac (2768634737090013676329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (162677810172782173308609480415997541405930112202276583760844968809163143884839824571592304262642006100312649 : Int) * (2768634737090013676329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (450395436198099924707373746760874360442280393403303689002935858904315160625632777792902624602420280248736251125401099292790585521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082E0AtanP5 * (q11EdgeS001G025082E0AtanDown ^ 2)) = N3.frac (450395436198099924707373746760874360442280393403303689002935858904315160625632777792902624602420280248736251125401099292790585521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (450395436198099924707373746760874360442280393403303689002935858904315160625632777792902624602420280248736251125401099292790585521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (450395436198099924707373746760874360442280393403303689002935858904315160625632777792902624602420280248736251125401099292790585521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082E0AtanP5 * (q11EdgeS001G025082E0AtanDown ^ 2)) = q11EdgeS001G025082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082E0AtanDown ^ 2) 5 q11EdgeS001G025082E0AtanP5 q11EdgeS001G025082E0AtanP6 q11EdgeS001G025082E0AtanP5_exact hBridge19
def q11EdgeS001G025082E0AtanSeries : QI := ⟨((821492544054907550823773422091630732645146910633987962594470803632090661807182670485246128780938771464478470145728238823769546495676584337893538771970606106947 : Rat) / (5005 * 2 ^ 520)), ((821492544070531920566200170416566703681876634105503135737544917341428361201959141033581180676457264600054917238975360286573355603435953140408452144190210569917 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G025082E0AtanShifted : QI := ⟨((821492544054907550823773422091630732645146910633987962594470803632090661807182670485246128780938771464478470145728238823769546495676584337893538771970606106947 : Rat) / (5005 * 2 ^ 520)), ((821492544070531920566200170416566703681876634105503135737544917341428361201959141033581180676457264600054917238975360286573355603435953140408452144190210569917 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G025082E0AtanPositive : QI := ⟨((499028450491136239376783485382030868934197912674088605249191894856893341911837567078389030617746682513182835345426071634639835141220340386437980606852148991844888119020562423 : Rat) / (95462799072265625 * 2 ^ 520)), ((499028450491434250581089563893217854428724599480195575192699240493306550078528864506165255917158106472681431052308998033526653630372204877685241697074813995977632574911076361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G025082E0AtanValue : QI := ⟨((837265560577 : Rat) / 549755813888), ((418632780289 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_001f31995a844ab4 : q11EdgeS001G025082E0AtanSeries.lo = N3.frac (821492544054907550823773422091630732645146910633987962594470803632090661807182670485246128780938771464478470145728238823769546495676584337893538771970606106947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8d09419585ac341 : q11EdgeS001G025082E0AtanSeries.hi = N3.frac (821492544070531920566200170416566703681876634105503135737544917341428361201959141033581180676457264600054917238975360286573355603435953140408452144190210569917) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E0AtanSeries_exact : atser q11EdgeS001G025082E0AtanRatio = q11EdgeS001G025082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G025082E0AtanRatio q11EdgeS001G025082E0AtanDown q11EdgeS001G025082E0AtanUp q11EdgeS001G025082E0AtanH0 q11EdgeS001G025082E0AtanP6 q11EdgeS001G025082E0AtanSeries
    q11EdgeS001G025082E0AtanDown_exact q11EdgeS001G025082E0AtanUp_exact q11EdgeS001G025082E0AtanH0_exact q11EdgeS001G025082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082E0AtanDown = N3.frac (52617817677) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G025082E0AtanUp = N3.frac (26308908839) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G025082E0AtanH0 = N3.frac (993408310660680650725792509212501930075362636454382913511651451069422952345896433497058664528739090973167000391377514278917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b97a6f4caf65294b
  have hBridge7 : q11EdgeS001G025082E0AtanP6 = N3.frac (450395436198099924707373746760874360442280393403303689002935858904315160625632777792902624602420280248736251125401099292790585521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7a1013fd6f655277
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (52617817677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52617817677 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G025082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (52617817677 : Int) * (993408310660680650725792509212501930075362636454382913511651451069422952345896433497058664528739090973167000391377514278917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (52270977369160269892611467971075769405716034074614753870700135867543383576135437976872788325946300615528817725866489689205518831015809 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanH0) = N3.frac (52270977369160269892611467971075769405716034074614753870700135867543383576135437976872788325946300615528817725866489689205518831015809) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (52617817677 : Int) * (450395436198099924707373746760874360442280393403303689002935858904315160625632777792902624602420280248736251125401099292790585521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (23698824944424507892080019384560056414855890822206867037417988941552652110346514754662004765944924919055248271376841106083428669486054054717 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanP6) = N3.frac (23698824944424507892080019384560056414855890822206867037417988941552652110346514754662004765944924919055248271376841106083428669486054054717) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23698824944424507892080019384560056414855890822206867037417988941552652110346514754662004765944924919055248271376841106083428669486054054717 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (23698824944424507892080019384560056414855890822206867037417988941552652110346514754662004765944924919055248271376841106083428669486054054717 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanP6) / (13 : Rat)) = N3.frac (23698824944424507892080019384560056414855890822206867037417988941552652110346514754662004765944924919055248271376841106083428669486054054717) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((52270977369160269892611467971075769405716034074614753870700135867543383576135437976872788325946300615528817725866489689205518831015809 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (23698824944424507892080019384560056414855890822206867037417988941552652110346514754662004765944924919055248271376841106083428669486054054717 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (821492544054907550823773422091630732645146910633987962594470803632090661807182670485246128780938771464478470145728238823769546495676584337893538771970606106947 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanH0) - ((q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanP6) / (13 : Rat))) = N3.frac (821492544054907550823773422091630732645146910633987962594470803632090661807182670485246128780938771464478470145728238823769546495676584337893538771970606106947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((52270977369160269892611467971075769405716034074614753870700135867543383576135437976872788325946300615528817725866489689205518831015809 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (23698824944424507892080019384560056414855890822206867037417988941552652110346514754662004765944924919055248271376841106083428669486054054717 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (821492544054907569071868629298501809546761836745231402033506736731378280619034155480788253747755132554222139923320426496310715455844236022133614276232228239037 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanH0) + ((q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanP6) / (13 : Rat))) = N3.frac (821492544054907569071868629298501809546761836745231402033506736731378280619034155480788253747755132554222139923320426496310715455844236022133614276232228239037) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26308908839 : Int) * 1099511627776 - (52617817677 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G025082E0AtanUp - q11EdgeS001G025082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((821492544054907569071868629298501809546761836745231402033506736731378280619034155480788253747755132554222139923320426496310715455844236022133614276232228239037 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (821492544070531920566200170416566703681876634105503135737544917341428361201959141033581180676457264600054917238975360286573355603435953140408452144190210569917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanH0) + ((q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G025082E0AtanUp - q11EdgeS001G025082E0AtanDown)) = N3.frac (821492544070531920566200170416566703681876634105503135737544917341428361201959141033581180676457264600054917238975360286573355603435953140408452144190210569917) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G025082E0AtanSeries.lo = N3.frac (821492544054907550823773422091630732645146910633987962594470803632090661807182670485246128780938771464478470145728238823769546495676584337893538771970606106947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_001f31995a844ab4
  have hBridge52 : q11EdgeS001G025082E0AtanSeries.hi = N3.frac (821492544070531920566200170416566703681876634105503135737544917341428361201959141033581180676457264600054917238975360286573355603435953140408452144190210569917) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8d09419585ac341
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (821492544054907550823773422091630732645146910633987962594470803632090661807182670485246128780938771464478470145728238823769546495676584337893538771970606106947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (821492544054907550823773422091630732645146910633987962594470803632090661807182670485246128780938771464478470145728238823769546495676584337893538771970606106947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanH0) - ((q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanP6) / (13 : Rat))) = q11EdgeS001G025082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (821492544070531920566200170416566703681876634105503135737544917341428361201959141033581180676457264600054917238975360286573355603435953140408452144190210569917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (821492544070531920566200170416566703681876634105503135737544917341428361201959141033581180676457264600054917238975360286573355603435953140408452144190210569917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanH0) + ((q11EdgeS001G025082E0AtanDown * q11EdgeS001G025082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G025082E0AtanUp - q11EdgeS001G025082E0AtanDown)) = q11EdgeS001G025082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1ff83ae68c5624cf : q11EdgeS001G025082E0AtanShifted.lo = N3.frac (821492544054907550823773422091630732645146910633987962594470803632090661807182670485246128780938771464478470145728238823769546495676584337893538771970606106947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_59c6ef765cd2faa0 : q11EdgeS001G025082E0AtanShifted.hi = N3.frac (821492544070531920566200170416566703681876634105503135737544917341428361201959141033581180676457264600054917238975360286573355603435953140408452144190210569917) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E0AtanShifted_exact : atanS q11EdgeS001G025082E0AtanReduced = q11EdgeS001G025082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G025082E0AtanReduced q11EdgeS001G025082E0AtanRatio q11EdgeS001G025082E0AtanIndex q11EdgeS001G025082E0AtanSeries q11EdgeS001G025082E0AtanShifted
    q11EdgeS001G025082E0AtanIndex_exact q11EdgeS001G025082E0AtanRatio_exact q11EdgeS001G025082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082E0AtanSeries.lo = N3.frac (821492544054907550823773422091630732645146910633987962594470803632090661807182670485246128780938771464478470145728238823769546495676584337893538771970606106947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_001f31995a844ab4
  have hBridge5 : q11EdgeS001G025082E0AtanSeries.hi = N3.frac (821492544070531920566200170416566703681876634105503135737544917341428361201959141033581180676457264600054917238975360286573355603435953140408452144190210569917) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8d09419585ac341
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (821492544054907550823773422091630732645146910633987962594470803632090661807182670485246128780938771464478470145728238823769546495676584337893538771970606106947 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (821492544054907550823773422091630732645146910633987962594470803632090661807182670485246128780938771464478470145728238823769546495676584337893538771970606106947 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G025082E0AtanSeries.lo) = N3.frac (821492544054907550823773422091630732645146910633987962594470803632090661807182670485246128780938771464478470145728238823769546495676584337893538771970606106947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (821492544070531920566200170416566703681876634105503135737544917341428361201959141033581180676457264600054917238975360286573355603435953140408452144190210569917 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (821492544070531920566200170416566703681876634105503135737544917341428361201959141033581180676457264600054917238975360286573355603435953140408452144190210569917 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G025082E0AtanSeries.hi) = N3.frac (821492544070531920566200170416566703681876634105503135737544917341428361201959141033581180676457264600054917238975360286573355603435953140408452144190210569917) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G025082E0AtanShifted.lo = N3.frac (821492544054907550823773422091630732645146910633987962594470803632090661807182670485246128780938771464478470145728238823769546495676584337893538771970606106947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ff83ae68c5624cf
  have hBridge17 : q11EdgeS001G025082E0AtanShifted.hi = N3.frac (821492544070531920566200170416566703681876634105503135737544917341428361201959141033581180676457264600054917238975360286573355603435953140408452144190210569917) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59c6ef765cd2faa0
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (821492544054907550823773422091630732645146910633987962594470803632090661807182670485246128780938771464478470145728238823769546495676584337893538771970606106947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (821492544054907550823773422091630732645146910633987962594470803632090661807182670485246128780938771464478470145728238823769546495676584337893538771970606106947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G025082E0AtanSeries.lo) = q11EdgeS001G025082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (821492544070531920566200170416566703681876634105503135737544917341428361201959141033581180676457264600054917238975360286573355603435953140408452144190210569917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (821492544070531920566200170416566703681876634105503135737544917341428361201959141033581180676457264600054917238975360286573355603435953140408452144190210569917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G025082E0AtanSeries.hi) = q11EdgeS001G025082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G025082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a0cc2780a069d4b0 : q11EdgeS001G025082E0AtanPositive.lo = N3.frac (499028450491136239376783485382030868934197912674088605249191894856893341911837567078389030617746682513182835345426071634639835141220340386437980606852148991844888119020562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1d87eda7ff33d5b : q11EdgeS001G025082E0AtanPositive.hi = N3.frac (499028450491434250581089563893217854428724599480195575192699240493306550078528864506165255917158106472681431052308998033526653630372204877685241697074813995977632574911076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082E0AtanPositive_exact : atanP q11EdgeS001G025082E0AtanMagnitude = q11EdgeS001G025082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G025082E0AtanMagnitude q11EdgeS001G025082E0AtanReduced q11EdgeS001G025082E0AtanShifted q11EdgeS001G025082E0AtanPositive
    q11EdgeS001G025082E0AtanReduced_exact q11EdgeS001G025082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082E0AtanMagnitude = N3.frac (3007525349919729131329) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (1 : Int) * 143927009525000000000 < (3007525349919729131329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2863598340394729131328 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G025082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G025082E0AtanShifted.lo = N3.frac (821492544054907550823773422091630732645146910633987962594470803632090661807182670485246128780938771464478470145728238823769546495676584337893538771970606106947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ff83ae68c5624cf
  have hBridge24 : q11EdgeS001G025082E0AtanShifted.hi = N3.frac (821492544070531920566200170416566703681876634105503135737544917341428361201959141033581180676457264600054917238975360286573355603435953140408452144190210569917) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59c6ef765cd2faa0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (821492544070531920566200170416566703681876634105503135737544917341428361201959141033581180676457264600054917238975360286573355603435953140408452144190210569917 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (499028450491136239376783485382030868934197912674088605249191894856893341911837567078389030617746682513182835345426071634639835141220340386437980606852148991844888119020562423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082E0AtanShifted.hi) = N3.frac (499028450491136239376783485382030868934197912674088605249191894856893341911837567078389030617746682513182835345426071634639835141220340386437980606852148991844888119020562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (821492544054907550823773422091630732645146910633987962594470803632090661807182670485246128780938771464478470145728238823769546495676584337893538771970606106947 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (499028450491434250581089563893217854428724599480195575192699240493306550078528864506165255917158106472681431052308998033526653630372204877685241697074813995977632574911076361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082E0AtanShifted.lo) = N3.frac (499028450491434250581089563893217854428724599480195575192699240493306550078528864506165255917158106472681431052308998033526653630372204877685241697074813995977632574911076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G025082E0AtanPositive.lo = N3.frac (499028450491136239376783485382030868934197912674088605249191894856893341911837567078389030617746682513182835345426071634639835141220340386437980606852148991844888119020562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0cc2780a069d4b0
  have hBridge46 : q11EdgeS001G025082E0AtanPositive.hi = N3.frac (499028450491434250581089563893217854428724599480195575192699240493306550078528864506165255917158106472681431052308998033526653630372204877685241697074813995977632574911076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1d87eda7ff33d5b
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (499028450491136239376783485382030868934197912674088605249191894856893341911837567078389030617746682513182835345426071634639835141220340386437980606852148991844888119020562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (499028450491136239376783485382030868934197912674088605249191894856893341911837567078389030617746682513182835345426071634639835141220340386437980606852148991844888119020562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082E0AtanShifted.hi) = q11EdgeS001G025082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (499028450491434250581089563893217854428724599480195575192699240493306550078528864506165255917158106472681431052308998033526653630372204877685241697074813995977632574911076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (499028450491434250581089563893217854428724599480195575192699240493306550078528864506165255917158106472681431052308998033526653630372204877685241697074813995977632574911076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082E0AtanShifted.lo) = q11EdgeS001G025082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G025082E0AtanValue_exact : atanI q11EdgeS001G025082E0AtanArgument = q11EdgeS001G025082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G025082E0AtanArgument q11EdgeS001G025082E0AtanMagnitude q11EdgeS001G025082E0AtanPositive q11EdgeS001G025082E0AtanValue
    q11EdgeS001G025082E0AtanMagnitude_exact q11EdgeS001G025082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082E0AtanArgument = N3.frac (3007525349919729131329) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (0 : Int) * 143927009525000000000 ≤ (3007525349919729131329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007525349919729131329 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G025082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082E0AtanPositive.lo = N3.frac (499028450491136239376783485382030868934197912674088605249191894856893341911837567078389030617746682513182835345426071634639835141220340386437980606852148991844888119020562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0cc2780a069d4b0
  have hBridge10 : q11EdgeS001G025082E0AtanPositive.hi = N3.frac (499028450491434250581089563893217854428724599480195575192699240493306550078528864506165255917158106472681431052308998033526653630372204877685241697074813995977632574911076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1d87eda7ff33d5b
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1674531121154 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (499028450491136239376783485382030868934197912674088605249191894856893341911837567078389030617746682513182835345426071634639835141220340386437980606852148991844888119020562423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 52698133449107348291725284835162880503927227690818437584890742015410588481776498941990402248102949067411791311428953953737474587480451675772234039133894648901416527748661248 rfl
  have hInt13 : (499028450491136239376783485382030868934197912674088605249191894856893341911837567078389030617746682513182835345426071634639835141220340386437980606852148991844888119020562423 : Int) * 1099511627776 < ((1674531121154 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 274968266401296452896595003817279794632958641118092347842386723931012404538331424001824933993720057063391965769739809154285172792762676168865951572562642951098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G025082E0AtanPositive.lo) = N3.frac (1674531121154) 1099511627776 := root129_rdn_cert (1674531121154 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1674531121156 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (499028450491434250581089563893217854428724599480195575192699240493306550078528864506165255917158106472681431052308998033526653630372204877685241697074813995977632574911076361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 52698517940766031469862043176257954221858379046776015463350445574072774369267850826942798444628005397579806132707862242934351643887469643524845410180980927319828135344603135 rfl
  have hInt17 : (499028450491434250581089563893217854428724599480195575192699240493306550078528864506165255917158106472681431052308998033526653630372204877685241697074813995977632574911076361 : Int) * 1099511627776 ≤ (1674531121156 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 274967881909637769718458245476184720915027489762134769963927020372350218650840072116872537797195000733223950948460900865088295736355658201113340201515556672680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G025082E0AtanPositive.hi) = N3.frac (1674531121156) 1099511627776 := root129_rup_cert (1674531121156 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G025082E0AtanValue.lo = N3.frac (837265560577) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G025082E0AtanValue.hi = N3.frac (418632780289) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1674531121154 : Int) * 549755813888 = (837265560577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G025082E0AtanPositive.lo) = q11EdgeS001G025082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1674531121156 : Int) * 274877906944 = (418632780289 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G025082E0AtanPositive.hi) = q11EdgeS001G025082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G025082E0 : EV := ⟨⟨((-133321690269 : Rat) / 1099511627776), ((-133321689985 : Rat) / 1099511627776)⟩, ⟨((963824099137 : Rat) / 1099511627776), ((963824099255 : Rat) / 1099511627776)⟩, ⟨((837265560577 : Rat) / 549755813888), ((418632780289 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G025082E0AtU_exact : edge q11EdgeS001G025082E0U q11EdgeS001G025082Y = q11EdgeS001G025082E0 := by
  refine q11Edge082_exact q11EdgeS001G025082E0U q11EdgeS001G025082Y q11EdgeS001G025082E0LogArgument q11EdgeS001G025082E0AtanArgument q11EdgeS001G025082E0LogValue q11EdgeS001G025082E0AtanValue q11EdgeS001G025082E0
    q11EdgeS001G025082E0LogArgument_exact q11EdgeS001G025082E0AtanArgument_exact q11EdgeS001G025082E0LogValue_exact q11EdgeS001G025082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082E0U = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hBridge5 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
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
  have hInt17 : 0 < (1253160120374639605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253160120374639604999 rfl
  have hInt18 : (0 : Int) * 1253160120374639605000 ≤ (3007525349919729131329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007525349919729131329 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G025082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250632024074927921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250632024074927920 rfl
  have hInt22 : (0 : Int) * 250632024074927921 ≤ (28785401905000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28785401905000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G025082E0LogValue.lo = N3.frac (963824099137) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G025082E0LogValue.hi = N3.frac (963824099255) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (963824099137 : Int) * (1099511627776 : Int) = (963824099137 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E0LogValue.lo) = N3.frac (963824099137) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (963824099255 : Int) * (1099511627776 : Int) = (963824099255 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E0LogValue.hi) = N3.frac (963824099255) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G025082E0AtanValue.lo = N3.frac (837265560577) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G025082E0AtanValue.hi = N3.frac (418632780289) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((963824099137 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-135687528639 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E0LogValue.lo) - (1 : Rat)) = N3.frac (-135687528639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1377864123817088095042907668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007525349919729131329 : Int) * (-135687528639 : Int) * (1377864123817088095042907668480000 : Int) = (-408083682049751742858326279631231 : Int) * 1253160120374639605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E0LogValue.lo) - (1 : Rat))) = N3.frac (-408083682049751742858326279631231) (1377864123817088095042907668480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152912693464200148504543232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28785401905000000 : Int) * (837265560577 : Int) * (2152912693464200148504543232 : Int) = (376578525975376073424765625 : Int) * 250632024074927921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G025082Y * q11EdgeS001G025082E0AtanValue.lo) = N3.frac (376578525975376073424765625) (2152912693464200148504543232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1377864123817088095042907668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152912693464200148504543232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1377864123817088095042907668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-408083682049751742858326279631231 : Int) * 2152912693464200148504543232 + (376578525975376073424765625 : Int) * 1377864123817088095042907668480000) * (1377864123817088095042907668480000 : Int) = (-167073425425511055866476279631231 : Int) * 1377864123817088095042907668480000 * 2152912693464200148504543232 := rfl
  have hBridge57 : ((q11EdgeS001G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082E0AtanValue.lo)) = N3.frac (-167073425425511055866476279631231) (1377864123817088095042907668480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((963824099255 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-135687528521 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E0LogValue.hi) - (1 : Rat)) = N3.frac (-135687528521) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1377864123817088095042907668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007525349919729131329 : Int) * (-135687528521 : Int) * (1377864123817088095042907668480000 : Int) = (-408083681694863751567798242134409 : Int) * 1253160120374639605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E0LogValue.hi) - (1 : Rat))) = N3.frac (-408083681694863751567798242134409) (1377864123817088095042907668480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1076456346732100074252271616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28785401905000000 : Int) * (418632780289 : Int) * (1076456346732100074252271616 : Int) = (188289262987912922664765625 : Int) * 250632024074927921 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G025082Y * q11EdgeS001G025082E0AtanValue.hi) = N3.frac (188289262987912922664765625) (1076456346732100074252271616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1377864123817088095042907668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1076456346732100074252271616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1377864123817088095042907668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-408083681694863751567798242134409 : Int) * 1076456346732100074252271616 + (188289262987912922664765625 : Int) * 1377864123817088095042907668480000) * (1377864123817088095042907668480000 : Int) = (-167073425070335210556898242134409 : Int) * 1377864123817088095042907668480000 * 1076456346732100074252271616 := rfl
  have hBridge77 : ((q11EdgeS001G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082E0AtanValue.hi)) = N3.frac (-167073425070335210556898242134409) (1377864123817088095042907668480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1377864123817088095042907668480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-133321690269 : Int) * 1377864123817088095042907668480000 ≤ (-167073425425511055866476279631231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593078544363962115628144204447744 rfl
  have hInt80 : (-167073425425511055866476279631231 : Int) * 1099511627776 < ((-133321690269 : Int)+1) * 1377864123817088095042907668480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784785579453125979414763464032255 rfl
  have hBridge81 : (rdn ((q11EdgeS001G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082E0AtanValue.lo))) = N3.frac (-133321690269) 1099511627776 := root129_rdn_cert (-133321690269 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1377864123817088095042907668480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-133321689985 : Int)-1) * 1377864123817088095042907668480000 < (-167073425070335210556898242134409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177503327178953870315595671535615 rfl
  have hInt84 : (-167073425070335210556898242134409 : Int) * 1099511627776 ≤ (-133321689985 : Int) * 1377864123817088095042907668480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200360796638134224727311996944384 rfl
  have hBridge85 : (rup ((q11EdgeS001G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082E0AtanValue.hi))) = N3.frac (-133321689985) 1099511627776 := root129_rup_cert (-133321689985 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G025082E0.g.lo = N3.frac (-133321690269) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-133321690269 : Int) * 1099511627776 = (-133321690269 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082E0AtanValue.lo))) = q11EdgeS001G025082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G025082E0.g.hi = N3.frac (-133321689985) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-133321689985 : Int) * 1099511627776 = (-133321689985 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082E0AtanValue.hi))) = q11EdgeS001G025082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G025082E0.l.lo = N3.frac (963824099137) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (963824099137 : Int) * 1099511627776 = (963824099137 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E0LogValue.lo) = q11EdgeS001G025082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G025082E0.l.hi = N3.frac (963824099255) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (963824099255 : Int) * 1099511627776 = (963824099255 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082E0LogValue.hi) = q11EdgeS001G025082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G025082E0.a.lo = N3.frac (837265560577) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (837265560577 : Int) * 549755813888 = (837265560577 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G025082E0AtanValue.lo = q11EdgeS001G025082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G025082E0.a.hi = N3.frac (418632780289) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (418632780289 : Int) * 274877906944 = (418632780289 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G025082E0AtanValue.hi = q11EdgeS001G025082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G025082E0_exact : edge (q11EdgeS001G025082X) q11EdgeS001G025082Y = q11EdgeS001G025082E0 := by
  rw [q11EdgeS001G025082E0U_exact]
  exact q11EdgeS001G025082E0AtU_exact

end Li2Lean.P0.Q11Data
end
