/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G026.Coordinates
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
def q11EdgeS003G026082P00U : Rat := ((670509254695901286759 : Rat) / 320910158181156205000)
def q11EdgeS003G026082P00LogArgument : Rat := ((463365070169665913844269186484831948724081 : Rat) / 102983329623854696771278350610002025000000)
def q11EdgeS003G026082P00AtanArgument : Rat := ((670509254695901286759 : Rat) / 117398507387500000000)
theorem q11EdgeS003G026082P00U_exact : q11EdgeS003G026082X - pinnedEdge 0 = q11EdgeS003G026082P00U := by
  have hBridge1 : q11EdgeS003G026082X = N3.frac (750736794241190338009) (320910158181156205000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750736794241190338009 : Int) * 32 - (8 : Int) * 320910158181156205000) * (320910158181156205000 : Int) = (670509254695901286759 : Int) * 320910158181156205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G026082X - pinnedEdge 0) = N3.frac (670509254695901286759) (320910158181156205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G026082P00U = N3.frac (670509254695901286759) (320910158181156205000) := rfl
  have hInt9 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (670509254695901286759 : Int) * 320910158181156205000 = (670509254695901286759 : Int) * 320910158181156205000 := rfl
  have hBridge12 : (q11EdgeS003G026082X - pinnedEdge 0) = q11EdgeS003G026082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G026082P00LogArgument_exact : q11EdgeS003G026082P00U ^ 2 + q11EdgeS003G026082Y ^ 2 = q11EdgeS003G026082P00LogArgument := by
  have hBridge1 : q11EdgeS003G026082P00U = N3.frac (670509254695901286759) (320910158181156205000) := rfl
  have hInt2 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (670509254695901286759 : Int) * (670509254695901286759 : Int) * (102983329623854696771278350610002025000000 : Int) = (449582660632853021769112936484831948724081 : Int) * 320910158181156205000 * 320910158181156205000 := rfl
  have hBridge6 : (q11EdgeS003G026082P00U * q11EdgeS003G026082P00U) = N3.frac (449582660632853021769112936484831948724081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P00U ^ 2) = (q11EdgeS003G026082P00U * q11EdgeS003G026082P00U) := pow_two q11EdgeS003G026082P00U
  have hBridge8 : (q11EdgeS003G026082P00U ^ 2) = N3.frac (449582660632853021769112936484831948724081) (102983329623854696771278350610002025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt10 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4119333184954187870851134024400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23479701477500000 : Int) * (23479701477500000 : Int) * (4119333184954187870851134024400081 : Int) = (551296381472515683006250000000000 : Int) * 64182031636231241 * 64182031636231241 := rfl
  have hBridge14 : (q11EdgeS003G026082Y * q11EdgeS003G026082Y) = N3.frac (551296381472515683006250000000000) (4119333184954187870851134024400081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G026082Y ^ 2) = (q11EdgeS003G026082Y * q11EdgeS003G026082Y) := pow_two q11EdgeS003G026082Y
  have hBridge16 : (q11EdgeS003G026082Y ^ 2) = N3.frac (551296381472515683006250000000000) (4119333184954187870851134024400081) := hBridge15.trans hBridge14
  have hInt17 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4119333184954187870851134024400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((449582660632853021769112936484831948724081 : Int) * 4119333184954187870851134024400081 + (551296381472515683006250000000000 : Int) * 102983329623854696771278350610002025000000) * (102983329623854696771278350610002025000000 : Int) = (463365070169665913844269186484831948724081 : Int) * 102983329623854696771278350610002025000000 * 4119333184954187870851134024400081 := rfl
  have hBridge21 : ((q11EdgeS003G026082P00U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = N3.frac (463365070169665913844269186484831948724081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G026082P00LogArgument = N3.frac (463365070169665913844269186484831948724081) (102983329623854696771278350610002025000000) := rfl
  have hInt23 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (463365070169665913844269186484831948724081 : Int) * 102983329623854696771278350610002025000000 = (463365070169665913844269186484831948724081 : Int) * 102983329623854696771278350610002025000000 := rfl
  have hBridge26 : ((q11EdgeS003G026082P00U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = q11EdgeS003G026082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G026082P00AtanArgument_exact : q11EdgeS003G026082P00U / q11EdgeS003G026082Y = q11EdgeS003G026082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G026082P00U = N3.frac (670509254695901286759) (320910158181156205000) := rfl
  have hBridge2 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23479701477500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (670509254695901286759 : Int) * 64182031636231241 * (117398507387500000000 : Int) = (670509254695901286759 : Int) * 320910158181156205000 * (23479701477500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G026082P00U / q11EdgeS003G026082Y) = N3.frac (670509254695901286759) (117398507387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G026082P00AtanArgument = N3.frac (670509254695901286759) (117398507387500000000) := rfl
  have hInt10 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (670509254695901286759 : Int) * 117398507387500000000 = (670509254695901286759 : Int) * 117398507387500000000 := rfl
  have hBridge13 : (q11EdgeS003G026082P00U / q11EdgeS003G026082Y) = q11EdgeS003G026082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G026082P00LogK : Int := 2
def q11EdgeS003G026082P00LogDown : Rat := ((309197666031 : Rat) / 274877906944)
def q11EdgeS003G026082P00LogUp : Rat := ((1236790664125 : Rat) / 1099511627776)
def q11EdgeS003G026082P00LogY : Rat := ((34319759087 : Rat) / 584075572975)
theorem q11EdgeS003G026082P00LogK_exact : logRed q11EdgeS003G026082P00LogArgument = q11EdgeS003G026082P00LogK := by
  have hBridge1 : q11EdgeS003G026082P00LogArgument = N3.frac (463365070169665913844269186484831948724081) (102983329623854696771278350610002025000000) := rfl
  have hInt2 : (102983329623854696771278350610002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (46783169636983409044999793280421246970321 : Int) * 463365070169665913844269186484831948724081 + (-210497046082872600619513164292317434071873 : Int) * 102983329623854696771278350610002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G026082P00LogArgument.num = (463365070169665913844269186484831948724081 : Int) ∧ q11EdgeS003G026082P00LogArgument.den = (102983329623854696771278350610002025000000 : Nat) := N3.canonical hInt2 (46783169636983409044999793280421246970321) (-210497046082872600619513164292317434071873) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 463365070169665913844269186484831948724081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (463365070169665913844269186484831948724081 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 463365070169665913844269186484831948724081 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 102983329623854696771278350610002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (102983329623854696771278350610002025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 102983329623854696771278350610002025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (411933318495418787085113402440008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (463365070169665913844269186484831948724081 : Int) * 1 * (411933318495418787085113402440008100000000 : Int) = (463365070169665913844269186484831948724081 : Int) * 102983329623854696771278350610002025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G026082P00LogArgument / pow2z (2 : Int)) = N3.frac (463365070169665913844269186484831948724081) (411933318495418787085113402440008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (411933318495418787085113402440008100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411933318495418787085113402440008099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (463365070169665913844269186484831948724081 : Int) * 3 ≤ (4 : Int) * 411933318495418787085113402440008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257638063472677406807646050305536553827757 rfl
  have hBridge42 : (q11EdgeS003G026082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (411933318495418787085113402440008100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411933318495418787085113402440008099999999 rfl
  have hInt45 : (2 : Int) * 411933318495418787085113402440008100000000 ≤ (463365070169665913844269186484831948724081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566228573518160167362580754574479646172243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G026082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G026082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G026082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 463365070169665913844269186484831948724081 : Int) - (Nat.log2 102983329623854696771278350610002025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G026082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G026082P00LogDown_exact : rdn (q11EdgeS003G026082P00LogArgument / pow2z q11EdgeS003G026082P00LogK) = q11EdgeS003G026082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G026082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G026082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P00LogArgument = N3.frac (463365070169665913844269186484831948724081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411933318495418787085113402440008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (463365070169665913844269186484831948724081 : Int) * 1 * (411933318495418787085113402440008100000000 : Int) = (463365070169665913844269186484831948724081 : Int) * 102983329623854696771278350610002025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P00LogArgument / pow2z q11EdgeS003G026082P00LogK) = N3.frac (463365070169665913844269186484831948724081) (411933318495418787085113402440008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (411933318495418787085113402440008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1236790664124 : Int) * 411933318495418787085113402440008100000000 ≤ (463365070169665913844269186484831948724081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37615298511027883425975408485062199673856 rfl
  have hInt18 : (463365070169665913844269186484831948724081 : Int) * 1099511627776 < ((1236790664124 : Int)+1) * 411933318495418787085113402440008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374318019984390903659137993954945900326143 rfl
  have hBridge19 : (rdn (q11EdgeS003G026082P00LogArgument / pow2z q11EdgeS003G026082P00LogK)) = N3.frac (1236790664124) 1099511627776 := root129_rdn_cert (1236790664124 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082P00LogDown = N3.frac (309197666031) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1236790664124 : Int) * 274877906944 = (309197666031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G026082P00LogArgument / pow2z q11EdgeS003G026082P00LogK)) = q11EdgeS003G026082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082P00LogUp_exact : rup (q11EdgeS003G026082P00LogArgument / pow2z q11EdgeS003G026082P00LogK) = q11EdgeS003G026082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G026082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G026082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P00LogArgument = N3.frac (463365070169665913844269186484831948724081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411933318495418787085113402440008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (463365070169665913844269186484831948724081 : Int) * 1 * (411933318495418787085113402440008100000000 : Int) = (463365070169665913844269186484831948724081 : Int) * 102983329623854696771278350610002025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P00LogArgument / pow2z q11EdgeS003G026082P00LogK) = N3.frac (463365070169665913844269186484831948724081) (411933318495418787085113402440008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (411933318495418787085113402440008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1236790664125 : Int)-1) * 411933318495418787085113402440008100000000 < (463365070169665913844269186484831948724081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37615298511027883425975408485062199673855 rfl
  have hInt18 : (463365070169665913844269186484831948724081 : Int) * 1099511627776 ≤ (1236790664125 : Int) * 411933318495418787085113402440008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 374318019984390903659137993954945900326144 rfl
  have hBridge19 : (rup (q11EdgeS003G026082P00LogArgument / pow2z q11EdgeS003G026082P00LogK)) = N3.frac (1236790664125) 1099511627776 := root129_rup_cert (1236790664125 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082P00LogUp = N3.frac (1236790664125) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1236790664125 : Int) * 1099511627776 = (1236790664125 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G026082P00LogArgument / pow2z q11EdgeS003G026082P00LogK)) = q11EdgeS003G026082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082P00LogY_exact : logCoordinate q11EdgeS003G026082P00LogDown = q11EdgeS003G026082P00LogY := by
  have hBridge1 : q11EdgeS003G026082P00LogDown = N3.frac (309197666031) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((309197666031 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (34319759087 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G026082P00LogDown - (1 : Rat)) = N3.frac (34319759087) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((309197666031 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (584075572975 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G026082P00LogDown + (1 : Rat)) = N3.frac (584075572975) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34319759087 : Int) * 274877906944 * (584075572975 : Int) = (34319759087 : Int) * 274877906944 * (584075572975 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G026082P00LogDown - (1 : Rat)) / (q11EdgeS003G026082P00LogDown + (1 : Rat))) = N3.frac (34319759087) (584075572975) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G026082P00LogDown = ((q11EdgeS003G026082P00LogDown - (1 : Rat)) / (q11EdgeS003G026082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G026082P00LogDown = N3.frac (34319759087) (584075572975) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G026082P00LogY = N3.frac (34319759087) (584075572975) := rfl
  have hInt23 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34319759087 : Int) * 584075572975 = (34319759087 : Int) * 584075572975 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G026082P00LogDown = q11EdgeS003G026082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G026082P00LogH0 : Rat := ((3205710064432878172033539808167529623334778298723955559462612004148617652997564097170458968261663948123763622451906575612 : Rat) / 3202017281705952344210828619565105892374732229484164578961324347746482730461537992046020285701545584723386096954345703125)
def q11EdgeS003G026082P00LogH1 : Rat := ((3135200318184502832507965434457432160911933621580281890803612867613073885964466787673793524631623 : Rat) / 9386108801656139420185469284163313374618075032745899374276320916722172142957869154939727783203125)
def q11EdgeS003G026082P00LogH2 : Rat := ((5516328153683616767473466077215110035118643263302052875326688853710388192 : Rat) / 27513604920205162279164113269212355336695611335759715266080211751220703125)
def q11EdgeS003G026082P00LogH3 : Rat := ((11552589401471635037860803307255708340622568288943 : Rat) / 80650935515638655350401748735800633869133458203125)
def q11EdgeS003G026082P00LogH4 : Rat := ((3763187637180927525518996 : Rat) / 33773283219661380484711875)
def q11EdgeS003G026082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082P00LogP1 : Rat := ((1177845863789719073569 : Rat) / 341144274946074550350625)
def q11EdgeS003G026082P00LogP2 : Rat := ((1387320878846549457094534805252679634397761 : Rat) / 116379416328482908153537876963637278310437890625)
def q11EdgeS003G026082P00LogP3 : Rat := ((1634050158898526249049321746845415317896927286144096442167879009 : Rat) / 39702171602027651196485011932485361236213003370504639633593379150390625)
def q11EdgeS003G026082P00LogP4 : Rat := ((1924659220883562356890272693356464669608291797501244258125928254782596163957161813121 : Rat) / 13544168544958354141681773858821520021093903366155698952779683862513956916245121435699462890625)
def q11EdgeS003G026082P00LogP5 : Rat := ((2266951902522447223617937438915607790589034024143814155229433092582479617621685586911052024483540428498849 : Rat) / 4620515558017247249943475641508089310786049393195042682483873517671692251748251070773478045745376024131870269775390625)
def q11EdgeS003G026082P00LogP6 : Rat := ((2670119921796298883259732520681817572946898370862564526135300477023465862412830676978932484835308842482920047794955317662822081 : Rat) / 1576262429916850871499697890517769953042425252435159016854105184444670984608153789253591227209012018362860139845530552429399549961090087890625)
theorem q11EdgeS003G026082P00LogH6_exact : hsum (q11EdgeS003G026082P00LogY ^ 2) 6 0 = q11EdgeS003G026082P00LogH6 := by
  have hBridge1 : q11EdgeS003G026082P00LogY = N3.frac (34319759087) (584075572975) := rfl
  have hInt2 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34319759087 : Int) * (34319759087 : Int) * (341144274946074550350625 : Int) = (1177845863789719073569 : Int) * 584075572975 * 584075572975 := rfl
  have hBridge6 : (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) = N3.frac (1177845863789719073569) (341144274946074550350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P00LogY ^ 2) = (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) := pow_two q11EdgeS003G026082P00LogY
  have hBridge8 : (q11EdgeS003G026082P00LogY ^ 2) = N3.frac (1177845863789719073569) (341144274946074550350625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G026082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G026082P00LogH5_exact : hsum (q11EdgeS003G026082P00LogY ^ 2) 5 1 = q11EdgeS003G026082P00LogH5 := by
  have hBridge1 : q11EdgeS003G026082P00LogY = N3.frac (34319759087) (584075572975) := rfl
  have hInt2 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34319759087 : Int) * (34319759087 : Int) * (341144274946074550350625 : Int) = (1177845863789719073569 : Int) * 584075572975 * 584075572975 := rfl
  have hBridge6 : (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) = N3.frac (1177845863789719073569) (341144274946074550350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P00LogY ^ 2) = (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) := pow_two q11EdgeS003G026082P00LogY
  have hBridge8 : (q11EdgeS003G026082P00LogY ^ 2) = N3.frac (1177845863789719073569) (341144274946074550350625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1177845863789719073569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 341144274946074550350625 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G026082P00LogY ^ 2) * q11EdgeS003G026082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082P00LogY ^ 2) * q11EdgeS003G026082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082P00LogY ^ 2) * q11EdgeS003G026082P00LogH6)) = q11EdgeS003G026082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P00LogY ^ 2) 5 0 q11EdgeS003G026082P00LogH6 q11EdgeS003G026082P00LogH5 q11EdgeS003G026082P00LogH6_exact hBridge32
theorem q11EdgeS003G026082P00LogH4_exact : hsum (q11EdgeS003G026082P00LogY ^ 2) 4 2 = q11EdgeS003G026082P00LogH4 := by
  have hBridge1 : q11EdgeS003G026082P00LogY = N3.frac (34319759087) (584075572975) := rfl
  have hInt2 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34319759087 : Int) * (34319759087 : Int) * (341144274946074550350625 : Int) = (1177845863789719073569 : Int) * 584075572975 * 584075572975 := rfl
  have hBridge6 : (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) = N3.frac (1177845863789719073569) (341144274946074550350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P00LogY ^ 2) = (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) := pow_two q11EdgeS003G026082P00LogY
  have hBridge8 : (q11EdgeS003G026082P00LogY ^ 2) = N3.frac (1177845863789719073569) (341144274946074550350625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P00LogH4 = N3.frac (3763187637180927525518996) (33773283219661380484711875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3752587024406820053856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1177845863789719073569 : Int) * (1 : Int) * (3752587024406820053856875 : Int) = (1177845863789719073569 : Int) * 341144274946074550350625 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G026082P00LogY ^ 2) * q11EdgeS003G026082P00LogH5) = N3.frac (1177845863789719073569) (3752587024406820053856875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3752587024406820053856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33773283219661380484711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3752587024406820053856875 + (1177845863789719073569 : Int) * 9) * (33773283219661380484711875 : Int) = (3763187637180927525518996 : Int) * 9 * 3752587024406820053856875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082P00LogY ^ 2) * q11EdgeS003G026082P00LogH5)) = N3.frac (3763187637180927525518996) (33773283219661380484711875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33773283219661380484711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33773283219661380484711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3763187637180927525518996 : Int) * 33773283219661380484711875 = (3763187637180927525518996 : Int) * 33773283219661380484711875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082P00LogY ^ 2) * q11EdgeS003G026082P00LogH5)) = q11EdgeS003G026082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P00LogY ^ 2) 4 1 q11EdgeS003G026082P00LogH5 q11EdgeS003G026082P00LogH4 q11EdgeS003G026082P00LogH5_exact hBridge32
theorem q11EdgeS003G026082P00LogH3_exact : hsum (q11EdgeS003G026082P00LogY ^ 2) 3 3 = q11EdgeS003G026082P00LogH3 := by
  have hBridge1 : q11EdgeS003G026082P00LogY = N3.frac (34319759087) (584075572975) := rfl
  have hInt2 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34319759087 : Int) * (34319759087 : Int) * (341144274946074550350625 : Int) = (1177845863789719073569 : Int) * 584075572975 * 584075572975 := rfl
  have hBridge6 : (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) = N3.frac (1177845863789719073569) (341144274946074550350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P00LogY ^ 2) = (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) := pow_two q11EdgeS003G026082P00LogY
  have hBridge8 : (q11EdgeS003G026082P00LogY ^ 2) = N3.frac (1177845863789719073569) (341144274946074550350625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P00LogH3 = N3.frac (11552589401471635037860803307255708340622568288943) (80650935515638655350401748735800633869133458203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P00LogH4 = N3.frac (3763187637180927525518996) (33773283219661380484711875) := rfl
  have hInt19 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33773283219661380484711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11521562216519807907200249819400090552733351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1177845863789719073569 : Int) * (3763187637180927525518996 : Int) * (11521562216519807907200249819400090552733351171875 : Int) = (4432454993118161522936212550802541127031016724 : Int) * 341144274946074550350625 * 33773283219661380484711875 := rfl
  have hBridge23 : ((q11EdgeS003G026082P00LogY ^ 2) * q11EdgeS003G026082P00LogH4) = N3.frac (4432454993118161522936212550802541127031016724) (11521562216519807907200249819400090552733351171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11521562216519807907200249819400090552733351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80650935515638655350401748735800633869133458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11521562216519807907200249819400090552733351171875 + (4432454993118161522936212550802541127031016724 : Int) * 7) * (80650935515638655350401748735800633869133458203125 : Int) = (11552589401471635037860803307255708340622568288943 : Int) * 7 * 11521562216519807907200249819400090552733351171875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082P00LogY ^ 2) * q11EdgeS003G026082P00LogH4)) = N3.frac (11552589401471635037860803307255708340622568288943) (80650935515638655350401748735800633869133458203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80650935515638655350401748735800633869133458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80650935515638655350401748735800633869133458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11552589401471635037860803307255708340622568288943 : Int) * 80650935515638655350401748735800633869133458203125 = (11552589401471635037860803307255708340622568288943 : Int) * 80650935515638655350401748735800633869133458203125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082P00LogY ^ 2) * q11EdgeS003G026082P00LogH4)) = q11EdgeS003G026082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P00LogY ^ 2) 3 2 q11EdgeS003G026082P00LogH4 q11EdgeS003G026082P00LogH3 q11EdgeS003G026082P00LogH4_exact hBridge32
theorem q11EdgeS003G026082P00LogH2_exact : hsum (q11EdgeS003G026082P00LogY ^ 2) 2 4 = q11EdgeS003G026082P00LogH2 := by
  have hBridge1 : q11EdgeS003G026082P00LogY = N3.frac (34319759087) (584075572975) := rfl
  have hInt2 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34319759087 : Int) * (34319759087 : Int) * (341144274946074550350625 : Int) = (1177845863789719073569 : Int) * 584075572975 * 584075572975 := rfl
  have hBridge6 : (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) = N3.frac (1177845863789719073569) (341144274946074550350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P00LogY ^ 2) = (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) := pow_two q11EdgeS003G026082P00LogY
  have hBridge8 : (q11EdgeS003G026082P00LogY ^ 2) = N3.frac (1177845863789719073569) (341144274946074550350625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P00LogH2 = N3.frac (5516328153683616767473466077215110035118643263302052875326688853710388192) (27513604920205162279164113269212355336695611335759715266080211751220703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P00LogH3 = N3.frac (11552589401471635037860803307255708340622568288943) (80650935515638655350401748735800633869133458203125) := rfl
  have hInt19 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80650935515638655350401748735800633869133458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27513604920205162279164113269212355336695611335759715266080211751220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1177845863789719073569 : Int) * (11552589401471635037860803307255708340622568288943 : Int) * (27513604920205162279164113269212355336695611335759715266080211751220703125 : Int) = (13607169642584311640643423372638967779520996150109822110646503466247567 : Int) * 341144274946074550350625 * 80650935515638655350401748735800633869133458203125 := rfl
  have hBridge23 : ((q11EdgeS003G026082P00LogY ^ 2) * q11EdgeS003G026082P00LogH3) = N3.frac (13607169642584311640643423372638967779520996150109822110646503466247567) (27513604920205162279164113269212355336695611335759715266080211751220703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27513604920205162279164113269212355336695611335759715266080211751220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27513604920205162279164113269212355336695611335759715266080211751220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27513604920205162279164113269212355336695611335759715266080211751220703125 + (13607169642584311640643423372638967779520996150109822110646503466247567 : Int) * 5) * (27513604920205162279164113269212355336695611335759715266080211751220703125 : Int) = (5516328153683616767473466077215110035118643263302052875326688853710388192 : Int) * 5 * 27513604920205162279164113269212355336695611335759715266080211751220703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082P00LogY ^ 2) * q11EdgeS003G026082P00LogH3)) = N3.frac (5516328153683616767473466077215110035118643263302052875326688853710388192) (27513604920205162279164113269212355336695611335759715266080211751220703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27513604920205162279164113269212355336695611335759715266080211751220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27513604920205162279164113269212355336695611335759715266080211751220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5516328153683616767473466077215110035118643263302052875326688853710388192 : Int) * 27513604920205162279164113269212355336695611335759715266080211751220703125 = (5516328153683616767473466077215110035118643263302052875326688853710388192 : Int) * 27513604920205162279164113269212355336695611335759715266080211751220703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082P00LogY ^ 2) * q11EdgeS003G026082P00LogH3)) = q11EdgeS003G026082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P00LogY ^ 2) 2 3 q11EdgeS003G026082P00LogH3 q11EdgeS003G026082P00LogH2 q11EdgeS003G026082P00LogH3_exact hBridge32
theorem q11EdgeS003G026082P00LogH1_exact : hsum (q11EdgeS003G026082P00LogY ^ 2) 1 5 = q11EdgeS003G026082P00LogH1 := by
  have hBridge1 : q11EdgeS003G026082P00LogY = N3.frac (34319759087) (584075572975) := rfl
  have hInt2 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34319759087 : Int) * (34319759087 : Int) * (341144274946074550350625 : Int) = (1177845863789719073569 : Int) * 584075572975 * 584075572975 := rfl
  have hBridge6 : (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) = N3.frac (1177845863789719073569) (341144274946074550350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P00LogY ^ 2) = (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) := pow_two q11EdgeS003G026082P00LogY
  have hBridge8 : (q11EdgeS003G026082P00LogY ^ 2) = N3.frac (1177845863789719073569) (341144274946074550350625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P00LogH1 = N3.frac (3135200318184502832507965434457432160911933621580281890803612867613073885964466787673793524631623) (9386108801656139420185469284163313374618075032745899374276320916722172142957869154939727783203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P00LogH2 = N3.frac (5516328153683616767473466077215110035118643263302052875326688853710388192) (27513604920205162279164113269212355336695611335759715266080211751220703125) := rfl
  have hInt19 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27513604920205162279164113269212355336695611335759715266080211751220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9386108801656139420185469284163313374618075032745899374276320916722172142957869154939727783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1177845863789719073569 : Int) * (5516328153683616767473466077215110035118643263302052875326688853710388192 : Int) * (9386108801656139420185469284163313374618075032745899374276320916722172142957869154939727783203125 : Int) = (6497384299123025779475673069661036039241943998315432711505895372349838311843736027217596897248 : Int) * 341144274946074550350625 * 27513604920205162279164113269212355336695611335759715266080211751220703125 := rfl
  have hBridge23 : ((q11EdgeS003G026082P00LogY ^ 2) * q11EdgeS003G026082P00LogH2) = N3.frac (6497384299123025779475673069661036039241943998315432711505895372349838311843736027217596897248) (9386108801656139420185469284163313374618075032745899374276320916722172142957869154939727783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9386108801656139420185469284163313374618075032745899374276320916722172142957869154939727783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9386108801656139420185469284163313374618075032745899374276320916722172142957869154939727783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9386108801656139420185469284163313374618075032745899374276320916722172142957869154939727783203125 + (6497384299123025779475673069661036039241943998315432711505895372349838311843736027217596897248 : Int) * 3) * (9386108801656139420185469284163313374618075032745899374276320916722172142957869154939727783203125 : Int) = (3135200318184502832507965434457432160911933621580281890803612867613073885964466787673793524631623 : Int) * 3 * 9386108801656139420185469284163313374618075032745899374276320916722172142957869154939727783203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082P00LogY ^ 2) * q11EdgeS003G026082P00LogH2)) = N3.frac (3135200318184502832507965434457432160911933621580281890803612867613073885964466787673793524631623) (9386108801656139420185469284163313374618075032745899374276320916722172142957869154939727783203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9386108801656139420185469284163313374618075032745899374276320916722172142957869154939727783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9386108801656139420185469284163313374618075032745899374276320916722172142957869154939727783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3135200318184502832507965434457432160911933621580281890803612867613073885964466787673793524631623 : Int) * 9386108801656139420185469284163313374618075032745899374276320916722172142957869154939727783203125 = (3135200318184502832507965434457432160911933621580281890803612867613073885964466787673793524631623 : Int) * 9386108801656139420185469284163313374618075032745899374276320916722172142957869154939727783203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082P00LogY ^ 2) * q11EdgeS003G026082P00LogH2)) = q11EdgeS003G026082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P00LogY ^ 2) 1 4 q11EdgeS003G026082P00LogH2 q11EdgeS003G026082P00LogH1 q11EdgeS003G026082P00LogH2_exact hBridge32
theorem q11EdgeS003G026082P00LogH0_exact : hsum (q11EdgeS003G026082P00LogY ^ 2) 0 6 = q11EdgeS003G026082P00LogH0 := by
  have hBridge1 : q11EdgeS003G026082P00LogY = N3.frac (34319759087) (584075572975) := rfl
  have hInt2 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34319759087 : Int) * (34319759087 : Int) * (341144274946074550350625 : Int) = (1177845863789719073569 : Int) * 584075572975 * 584075572975 := rfl
  have hBridge6 : (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) = N3.frac (1177845863789719073569) (341144274946074550350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P00LogY ^ 2) = (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) := pow_two q11EdgeS003G026082P00LogY
  have hBridge8 : (q11EdgeS003G026082P00LogY ^ 2) = N3.frac (1177845863789719073569) (341144274946074550350625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P00LogH0 = N3.frac (3205710064432878172033539808167529623334778298723955559462612004148617652997564097170458968261663948123763622451906575612) (3202017281705952344210828619565105892374732229484164578961324347746482730461537992046020285701545584723386096954345703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P00LogH1 = N3.frac (3135200318184502832507965434457432160911933621580281890803612867613073885964466787673793524631623) (9386108801656139420185469284163313374618075032745899374276320916722172142957869154939727783203125) := rfl
  have hInt19 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9386108801656139420185469284163313374618075032745899374276320916722172142957869154939727783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3202017281705952344210828619565105892374732229484164578961324347746482730461537992046020285701545584723386096954345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1177845863789719073569 : Int) * (3135200318184502832507965434457432160911933621580281890803612867613073885964466787673793524631623 : Int) * (3202017281705952344210828619565105892374732229484164578961324347746482730461537992046020285701545584723386096954345703125 : Int) = (3692782726925827822711188602423730960046069239790980501287656402134922536026105124438682560118363400377525497560872487 : Int) * 341144274946074550350625 * 9386108801656139420185469284163313374618075032745899374276320916722172142957869154939727783203125 := rfl
  have hBridge23 : ((q11EdgeS003G026082P00LogY ^ 2) * q11EdgeS003G026082P00LogH1) = N3.frac (3692782726925827822711188602423730960046069239790980501287656402134922536026105124438682560118363400377525497560872487) (3202017281705952344210828619565105892374732229484164578961324347746482730461537992046020285701545584723386096954345703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3202017281705952344210828619565105892374732229484164578961324347746482730461537992046020285701545584723386096954345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3202017281705952344210828619565105892374732229484164578961324347746482730461537992046020285701545584723386096954345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3202017281705952344210828619565105892374732229484164578961324347746482730461537992046020285701545584723386096954345703125 + (3692782726925827822711188602423730960046069239790980501287656402134922536026105124438682560118363400377525497560872487 : Int) * 1) * (3202017281705952344210828619565105892374732229484164578961324347746482730461537992046020285701545584723386096954345703125 : Int) = (3205710064432878172033539808167529623334778298723955559462612004148617652997564097170458968261663948123763622451906575612 : Int) * 1 * 3202017281705952344210828619565105892374732229484164578961324347746482730461537992046020285701545584723386096954345703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082P00LogY ^ 2) * q11EdgeS003G026082P00LogH1)) = N3.frac (3205710064432878172033539808167529623334778298723955559462612004148617652997564097170458968261663948123763622451906575612) (3202017281705952344210828619565105892374732229484164578961324347746482730461537992046020285701545584723386096954345703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3202017281705952344210828619565105892374732229484164578961324347746482730461537992046020285701545584723386096954345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3202017281705952344210828619565105892374732229484164578961324347746482730461537992046020285701545584723386096954345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3205710064432878172033539808167529623334778298723955559462612004148617652997564097170458968261663948123763622451906575612 : Int) * 3202017281705952344210828619565105892374732229484164578961324347746482730461537992046020285701545584723386096954345703125 = (3205710064432878172033539808167529623334778298723955559462612004148617652997564097170458968261663948123763622451906575612 : Int) * 3202017281705952344210828619565105892374732229484164578961324347746482730461537992046020285701545584723386096954345703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082P00LogY ^ 2) * q11EdgeS003G026082P00LogH1)) = q11EdgeS003G026082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P00LogY ^ 2) 0 5 q11EdgeS003G026082P00LogH1 q11EdgeS003G026082P00LogH0 q11EdgeS003G026082P00LogH1_exact hBridge32
theorem q11EdgeS003G026082P00LogP0_exact : (q11EdgeS003G026082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G026082P00LogP0 := by
  have hBridge1 : q11EdgeS003G026082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G026082P00LogP1_exact : (q11EdgeS003G026082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G026082P00LogP1 := by
  have hBridge1 : q11EdgeS003G026082P00LogP1 = N3.frac (1177845863789719073569) (341144274946074550350625) := rfl
  have hBridge2 : q11EdgeS003G026082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082P00LogY = N3.frac (34319759087) (584075572975) := rfl
  have hInt4 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34319759087 : Int) * (34319759087 : Int) * (341144274946074550350625 : Int) = (1177845863789719073569 : Int) * 584075572975 * 584075572975 := rfl
  have hBridge8 : (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) = N3.frac (1177845863789719073569) (341144274946074550350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P00LogY ^ 2) = (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) := pow_two q11EdgeS003G026082P00LogY
  have hBridge10 : (q11EdgeS003G026082P00LogY ^ 2) = N3.frac (1177845863789719073569) (341144274946074550350625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1177845863789719073569 : Int) * (341144274946074550350625 : Int) = (1177845863789719073569 : Int) * 1 * 341144274946074550350625 := rfl
  have hBridge15 : (q11EdgeS003G026082P00LogP0 * (q11EdgeS003G026082P00LogY ^ 2)) = N3.frac (1177845863789719073569) (341144274946074550350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1177845863789719073569 : Int) * 341144274946074550350625 = (1177845863789719073569 : Int) * 341144274946074550350625 := rfl
  have hBridge19 : (q11EdgeS003G026082P00LogP0 * (q11EdgeS003G026082P00LogY ^ 2)) = q11EdgeS003G026082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P00LogY ^ 2) 0 q11EdgeS003G026082P00LogP0 q11EdgeS003G026082P00LogP1 q11EdgeS003G026082P00LogP0_exact hBridge19
theorem q11EdgeS003G026082P00LogP2_exact : (q11EdgeS003G026082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G026082P00LogP2 := by
  have hBridge1 : q11EdgeS003G026082P00LogP2 = N3.frac (1387320878846549457094534805252679634397761) (116379416328482908153537876963637278310437890625) := rfl
  have hBridge2 : q11EdgeS003G026082P00LogP1 = N3.frac (1177845863789719073569) (341144274946074550350625) := rfl
  have hBridge3 : q11EdgeS003G026082P00LogY = N3.frac (34319759087) (584075572975) := rfl
  have hInt4 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34319759087 : Int) * (34319759087 : Int) * (341144274946074550350625 : Int) = (1177845863789719073569 : Int) * 584075572975 * 584075572975 := rfl
  have hBridge8 : (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) = N3.frac (1177845863789719073569) (341144274946074550350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P00LogY ^ 2) = (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) := pow_two q11EdgeS003G026082P00LogY
  have hBridge10 : (q11EdgeS003G026082P00LogY ^ 2) = N3.frac (1177845863789719073569) (341144274946074550350625) := hBridge9.trans hBridge8
  have hInt11 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (116379416328482908153537876963637278310437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1177845863789719073569 : Int) * (1177845863789719073569 : Int) * (116379416328482908153537876963637278310437890625 : Int) = (1387320878846549457094534805252679634397761 : Int) * 341144274946074550350625 * 341144274946074550350625 := rfl
  have hBridge15 : (q11EdgeS003G026082P00LogP1 * (q11EdgeS003G026082P00LogY ^ 2)) = N3.frac (1387320878846549457094534805252679634397761) (116379416328482908153537876963637278310437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (116379416328482908153537876963637278310437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (116379416328482908153537876963637278310437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1387320878846549457094534805252679634397761 : Int) * 116379416328482908153537876963637278310437890625 = (1387320878846549457094534805252679634397761 : Int) * 116379416328482908153537876963637278310437890625 := rfl
  have hBridge19 : (q11EdgeS003G026082P00LogP1 * (q11EdgeS003G026082P00LogY ^ 2)) = q11EdgeS003G026082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P00LogY ^ 2) 1 q11EdgeS003G026082P00LogP1 q11EdgeS003G026082P00LogP2 q11EdgeS003G026082P00LogP1_exact hBridge19
theorem q11EdgeS003G026082P00LogP3_exact : (q11EdgeS003G026082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G026082P00LogP3 := by
  have hBridge1 : q11EdgeS003G026082P00LogP3 = N3.frac (1634050158898526249049321746845415317896927286144096442167879009) (39702171602027651196485011932485361236213003370504639633593379150390625) := rfl
  have hBridge2 : q11EdgeS003G026082P00LogP2 = N3.frac (1387320878846549457094534805252679634397761) (116379416328482908153537876963637278310437890625) := rfl
  have hBridge3 : q11EdgeS003G026082P00LogY = N3.frac (34319759087) (584075572975) := rfl
  have hInt4 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34319759087 : Int) * (34319759087 : Int) * (341144274946074550350625 : Int) = (1177845863789719073569 : Int) * 584075572975 * 584075572975 := rfl
  have hBridge8 : (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) = N3.frac (1177845863789719073569) (341144274946074550350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P00LogY ^ 2) = (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) := pow_two q11EdgeS003G026082P00LogY
  have hBridge10 : (q11EdgeS003G026082P00LogY ^ 2) = N3.frac (1177845863789719073569) (341144274946074550350625) := hBridge9.trans hBridge8
  have hInt11 : (116379416328482908153537876963637278310437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39702171602027651196485011932485361236213003370504639633593379150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1387320878846549457094534805252679634397761 : Int) * (1177845863789719073569 : Int) * (39702171602027651196485011932485361236213003370504639633593379150390625 : Int) = (1634050158898526249049321746845415317896927286144096442167879009 : Int) * 116379416328482908153537876963637278310437890625 * 341144274946074550350625 := rfl
  have hBridge15 : (q11EdgeS003G026082P00LogP2 * (q11EdgeS003G026082P00LogY ^ 2)) = N3.frac (1634050158898526249049321746845415317896927286144096442167879009) (39702171602027651196485011932485361236213003370504639633593379150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39702171602027651196485011932485361236213003370504639633593379150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39702171602027651196485011932485361236213003370504639633593379150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1634050158898526249049321746845415317896927286144096442167879009 : Int) * 39702171602027651196485011932485361236213003370504639633593379150390625 = (1634050158898526249049321746845415317896927286144096442167879009 : Int) * 39702171602027651196485011932485361236213003370504639633593379150390625 := rfl
  have hBridge19 : (q11EdgeS003G026082P00LogP2 * (q11EdgeS003G026082P00LogY ^ 2)) = q11EdgeS003G026082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P00LogY ^ 2) 2 q11EdgeS003G026082P00LogP2 q11EdgeS003G026082P00LogP3 q11EdgeS003G026082P00LogP2_exact hBridge19
theorem q11EdgeS003G026082P00LogP4_exact : (q11EdgeS003G026082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G026082P00LogP4 := by
  have hBridge1 : q11EdgeS003G026082P00LogP4 = N3.frac (1924659220883562356890272693356464669608291797501244258125928254782596163957161813121) (13544168544958354141681773858821520021093903366155698952779683862513956916245121435699462890625) := rfl
  have hBridge2 : q11EdgeS003G026082P00LogP3 = N3.frac (1634050158898526249049321746845415317896927286144096442167879009) (39702171602027651196485011932485361236213003370504639633593379150390625) := rfl
  have hBridge3 : q11EdgeS003G026082P00LogY = N3.frac (34319759087) (584075572975) := rfl
  have hInt4 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34319759087 : Int) * (34319759087 : Int) * (341144274946074550350625 : Int) = (1177845863789719073569 : Int) * 584075572975 * 584075572975 := rfl
  have hBridge8 : (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) = N3.frac (1177845863789719073569) (341144274946074550350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P00LogY ^ 2) = (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) := pow_two q11EdgeS003G026082P00LogY
  have hBridge10 : (q11EdgeS003G026082P00LogY ^ 2) = N3.frac (1177845863789719073569) (341144274946074550350625) := hBridge9.trans hBridge8
  have hInt11 : (39702171602027651196485011932485361236213003370504639633593379150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13544168544958354141681773858821520021093903366155698952779683862513956916245121435699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1634050158898526249049321746845415317896927286144096442167879009 : Int) * (1177845863789719073569 : Int) * (13544168544958354141681773858821520021093903366155698952779683862513956916245121435699462890625 : Int) = (1924659220883562356890272693356464669608291797501244258125928254782596163957161813121 : Int) * 39702171602027651196485011932485361236213003370504639633593379150390625 * 341144274946074550350625 := rfl
  have hBridge15 : (q11EdgeS003G026082P00LogP3 * (q11EdgeS003G026082P00LogY ^ 2)) = N3.frac (1924659220883562356890272693356464669608291797501244258125928254782596163957161813121) (13544168544958354141681773858821520021093903366155698952779683862513956916245121435699462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13544168544958354141681773858821520021093903366155698952779683862513956916245121435699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13544168544958354141681773858821520021093903366155698952779683862513956916245121435699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1924659220883562356890272693356464669608291797501244258125928254782596163957161813121 : Int) * 13544168544958354141681773858821520021093903366155698952779683862513956916245121435699462890625 = (1924659220883562356890272693356464669608291797501244258125928254782596163957161813121 : Int) * 13544168544958354141681773858821520021093903366155698952779683862513956916245121435699462890625 := rfl
  have hBridge19 : (q11EdgeS003G026082P00LogP3 * (q11EdgeS003G026082P00LogY ^ 2)) = q11EdgeS003G026082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P00LogY ^ 2) 3 q11EdgeS003G026082P00LogP3 q11EdgeS003G026082P00LogP4 q11EdgeS003G026082P00LogP3_exact hBridge19
theorem q11EdgeS003G026082P00LogP5_exact : (q11EdgeS003G026082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G026082P00LogP5 := by
  have hBridge1 : q11EdgeS003G026082P00LogP5 = N3.frac (2266951902522447223617937438915607790589034024143814155229433092582479617621685586911052024483540428498849) (4620515558017247249943475641508089310786049393195042682483873517671692251748251070773478045745376024131870269775390625) := rfl
  have hBridge2 : q11EdgeS003G026082P00LogP4 = N3.frac (1924659220883562356890272693356464669608291797501244258125928254782596163957161813121) (13544168544958354141681773858821520021093903366155698952779683862513956916245121435699462890625) := rfl
  have hBridge3 : q11EdgeS003G026082P00LogY = N3.frac (34319759087) (584075572975) := rfl
  have hInt4 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34319759087 : Int) * (34319759087 : Int) * (341144274946074550350625 : Int) = (1177845863789719073569 : Int) * 584075572975 * 584075572975 := rfl
  have hBridge8 : (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) = N3.frac (1177845863789719073569) (341144274946074550350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P00LogY ^ 2) = (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) := pow_two q11EdgeS003G026082P00LogY
  have hBridge10 : (q11EdgeS003G026082P00LogY ^ 2) = N3.frac (1177845863789719073569) (341144274946074550350625) := hBridge9.trans hBridge8
  have hInt11 : (13544168544958354141681773858821520021093903366155698952779683862513956916245121435699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4620515558017247249943475641508089310786049393195042682483873517671692251748251070773478045745376024131870269775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1924659220883562356890272693356464669608291797501244258125928254782596163957161813121 : Int) * (1177845863789719073569 : Int) * (4620515558017247249943475641508089310786049393195042682483873517671692251748251070773478045745376024131870269775390625 : Int) = (2266951902522447223617937438915607790589034024143814155229433092582479617621685586911052024483540428498849 : Int) * 13544168544958354141681773858821520021093903366155698952779683862513956916245121435699462890625 * 341144274946074550350625 := rfl
  have hBridge15 : (q11EdgeS003G026082P00LogP4 * (q11EdgeS003G026082P00LogY ^ 2)) = N3.frac (2266951902522447223617937438915607790589034024143814155229433092582479617621685586911052024483540428498849) (4620515558017247249943475641508089310786049393195042682483873517671692251748251070773478045745376024131870269775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4620515558017247249943475641508089310786049393195042682483873517671692251748251070773478045745376024131870269775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4620515558017247249943475641508089310786049393195042682483873517671692251748251070773478045745376024131870269775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2266951902522447223617937438915607790589034024143814155229433092582479617621685586911052024483540428498849 : Int) * 4620515558017247249943475641508089310786049393195042682483873517671692251748251070773478045745376024131870269775390625 = (2266951902522447223617937438915607790589034024143814155229433092582479617621685586911052024483540428498849 : Int) * 4620515558017247249943475641508089310786049393195042682483873517671692251748251070773478045745376024131870269775390625 := rfl
  have hBridge19 : (q11EdgeS003G026082P00LogP4 * (q11EdgeS003G026082P00LogY ^ 2)) = q11EdgeS003G026082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P00LogY ^ 2) 4 q11EdgeS003G026082P00LogP4 q11EdgeS003G026082P00LogP5 q11EdgeS003G026082P00LogP4_exact hBridge19
theorem q11EdgeS003G026082P00LogP6_exact : (q11EdgeS003G026082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G026082P00LogP6 := by
  have hBridge1 : q11EdgeS003G026082P00LogP6 = N3.frac (2670119921796298883259732520681817572946898370862564526135300477023465862412830676978932484835308842482920047794955317662822081) (1576262429916850871499697890517769953042425252435159016854105184444670984608153789253591227209012018362860139845530552429399549961090087890625) := rfl
  have hBridge2 : q11EdgeS003G026082P00LogP5 = N3.frac (2266951902522447223617937438915607790589034024143814155229433092582479617621685586911052024483540428498849) (4620515558017247249943475641508089310786049393195042682483873517671692251748251070773478045745376024131870269775390625) := rfl
  have hBridge3 : q11EdgeS003G026082P00LogY = N3.frac (34319759087) (584075572975) := rfl
  have hInt4 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34319759087 : Int) * (34319759087 : Int) * (341144274946074550350625 : Int) = (1177845863789719073569 : Int) * 584075572975 * 584075572975 := rfl
  have hBridge8 : (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) = N3.frac (1177845863789719073569) (341144274946074550350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P00LogY ^ 2) = (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) := pow_two q11EdgeS003G026082P00LogY
  have hBridge10 : (q11EdgeS003G026082P00LogY ^ 2) = N3.frac (1177845863789719073569) (341144274946074550350625) := hBridge9.trans hBridge8
  have hInt11 : (4620515558017247249943475641508089310786049393195042682483873517671692251748251070773478045745376024131870269775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1576262429916850871499697890517769953042425252435159016854105184444670984608153789253591227209012018362860139845530552429399549961090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2266951902522447223617937438915607790589034024143814155229433092582479617621685586911052024483540428498849 : Int) * (1177845863789719073569 : Int) * (1576262429916850871499697890517769953042425252435159016854105184444670984608153789253591227209012018362860139845530552429399549961090087890625 : Int) = (2670119921796298883259732520681817572946898370862564526135300477023465862412830676978932484835308842482920047794955317662822081 : Int) * 4620515558017247249943475641508089310786049393195042682483873517671692251748251070773478045745376024131870269775390625 * 341144274946074550350625 := rfl
  have hBridge15 : (q11EdgeS003G026082P00LogP5 * (q11EdgeS003G026082P00LogY ^ 2)) = N3.frac (2670119921796298883259732520681817572946898370862564526135300477023465862412830676978932484835308842482920047794955317662822081) (1576262429916850871499697890517769953042425252435159016854105184444670984608153789253591227209012018362860139845530552429399549961090087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1576262429916850871499697890517769953042425252435159016854105184444670984608153789253591227209012018362860139845530552429399549961090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1576262429916850871499697890517769953042425252435159016854105184444670984608153789253591227209012018362860139845530552429399549961090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2670119921796298883259732520681817572946898370862564526135300477023465862412830676978932484835308842482920047794955317662822081 : Int) * 1576262429916850871499697890517769953042425252435159016854105184444670984608153789253591227209012018362860139845530552429399549961090087890625 = (2670119921796298883259732520681817572946898370862564526135300477023465862412830676978932484835308842482920047794955317662822081 : Int) * 1576262429916850871499697890517769953042425252435159016854105184444670984608153789253591227209012018362860139845530552429399549961090087890625 := rfl
  have hBridge19 : (q11EdgeS003G026082P00LogP5 * (q11EdgeS003G026082P00LogY ^ 2)) = q11EdgeS003G026082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P00LogY ^ 2) 5 q11EdgeS003G026082P00LogP5 q11EdgeS003G026082P00LogP6 q11EdgeS003G026082P00LogP5_exact hBridge19
def q11EdgeS003G026082P00LogPositive : QI := ⟨((826804214543 : Rat) / 549755813888), ((51675263409 : Rat) / 34359738368)⟩
theorem q11EdgeS003G026082P00LogPositive_exact : logPos q11EdgeS003G026082P00LogArgument q11EdgeS003G026082P00LogK = q11EdgeS003G026082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G026082P00LogArgument q11EdgeS003G026082P00LogK q11EdgeS003G026082P00LogDown q11EdgeS003G026082P00LogUp q11EdgeS003G026082P00LogY q11EdgeS003G026082P00LogH0 q11EdgeS003G026082P00LogP6 q11EdgeS003G026082P00LogPositive
    q11EdgeS003G026082P00LogDown_exact q11EdgeS003G026082P00LogUp_exact q11EdgeS003G026082P00LogY_exact q11EdgeS003G026082P00LogH0_exact q11EdgeS003G026082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P00LogDown = N3.frac (309197666031) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G026082P00LogUp = N3.frac (1236790664125) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G026082P00LogY = N3.frac (34319759087) (584075572975) := rfl
  have hBridge7 : q11EdgeS003G026082P00LogH0 = N3.frac (3205710064432878172033539808167529623334778298723955559462612004148617652997564097170458968261663948123763622451906575612) (3202017281705952344210828619565105892374732229484164578961324347746482730461537992046020285701545584723386096954345703125) := rfl
  have hBridge8 : q11EdgeS003G026082P00LogP6 = N3.frac (2670119921796298883259732520681817572946898370862564526135300477023465862412830676978932484835308842482920047794955317662822081) (1576262429916850871499697890517769953042425252435159016854105184444670984608153789253591227209012018362860139845530552429399549961090087890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (309197666031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309197666030 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G026082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (584075572975 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584075572974 rfl
  have hInt15 : (0 : Int) * 584075572975 ≤ (34319759087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34319759087 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G026082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3202017281705952344210828619565105892374732229484164578961324347746482730461537992046020285701545584723386096954345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1870220078488256100912984150172017519405320410348162615146035148774845050835265288904010290939603437240393141460758368968963623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34319759087 : Int) * (3205710064432878172033539808167529623334778298723955559462612004148617652997564097170458968261663948123763622451906575612 : Int) * (1870220078488256100912984150172017519405320410348162615146035148774845050835265288904010290939603437240393141460758368968963623046875 : Int) = (110019197114107626146212027100133811608785444760761874316451147166134802394951763212730810163958885877360833182283857918834989586244 : Int) * 584075572975 * 3202017281705952344210828619565105892374732229484164578961324347746482730461537992046020285701545584723386096954345703125 := rfl
  have hBridge21 : (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogH0) = N3.frac (110019197114107626146212027100133811608785444760761874316451147166134802394951763212730810163958885877360833182283857918834989586244) (1870220078488256100912984150172017519405320410348162615146035148774845050835265288904010290939603437240393141460758368968963623046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1870220078488256100912984150172017519405320410348162615146035148774845050835265288904010290939603437240393141460758368968963623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1870220078488256100912984150172017519405320410348162615146035148774845050835265288904010290939603437240393141460758368968963623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (110019197114107626146212027100133811608785444760761874316451147166134802394951763212730810163958885877360833182283857918834989586244 : Int) * (1870220078488256100912984150172017519405320410348162615146035148774845050835265288904010290939603437240393141460758368968963623046875 : Int) = (220038394228215252292424054200267623217570889521523748632902294332269604789903526425461620327917771754721666364567715837669979172488 : Int) * 1 * 1870220078488256100912984150172017519405320410348162615146035148774845050835265288904010290939603437240393141460758368968963623046875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogH0)) = N3.frac (220038394228215252292424054200267623217570889521523748632902294332269604789903526425461620327917771754721666364567715837669979172488) (1870220078488256100912984150172017519405320410348162615146035148774845050835265288904010290939603437240393141460758368968963623046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1576262429916850871499697890517769953042425252435159016854105184444670984608153789253591227209012018362860139845530552429399549961090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (920656381912650454378814142943565304742493373799674516804299167585439262520364830315208693608537104708948757640066885403069820378730832040309906005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34319759087 : Int) * (2670119921796298883259732520681817572946898370862564526135300477023465862412830676978932484835308842482920047794955317662822081 : Int) * (920656381912650454378814142943565304742493373799674516804299167585439262520364830315208693608537104708948757640066885403069820378730832040309906005859375 : Int) = (91637872449448257961721157357859224084820600731875994923955827537801527243777037371640079853986080345254646952605392076117609716464000047 : Int) * 584075572975 * 1576262429916850871499697890517769953042425252435159016854105184444670984608153789253591227209012018362860139845530552429399549961090087890625 := rfl
  have hBridge31 : (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogP6) = N3.frac (91637872449448257961721157357859224084820600731875994923955827537801527243777037371640079853986080345254646952605392076117609716464000047) (920656381912650454378814142943565304742493373799674516804299167585439262520364830315208693608537104708948757640066885403069820378730832040309906005859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (584075572975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (34319759087 : Int) * (34319759087 : Int) * (341144274946074550350625 : Int) = (1177845863789719073569 : Int) * 584075572975 * 584075572975 := rfl
  have hBridge36 : (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) = N3.frac (1177845863789719073569) (341144274946074550350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G026082P00LogY ^ 2) = (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogY) := pow_two q11EdgeS003G026082P00LogY
  have hBridge38 : (q11EdgeS003G026082P00LogY ^ 2) = N3.frac (1177845863789719073569) (341144274946074550350625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 341144274946074550350625 - (1177845863789719073569 : Int) * 1) * (341144274946074550350625 : Int) = (339966429082284831277056 : Int) * 1 * 341144274946074550350625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G026082P00LogY ^ 2)) = N3.frac (339966429082284831277056) (341144274946074550350625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (920656381912650454378814142943565304742493373799674516804299167585439262520364830315208693608537104708948757640066885403069820378730832040309906005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (341144274946074550350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (917477693624304312661211319021019712258002601342343416024831957568106610389158014104587858487497773635725318997710667037481865052160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (339966429082284831277056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (91637872449448257961721157357859224084820600731875994923955827537801527243777037371640079853986080345254646952605392076117609716464000047 : Int) * 341144274946074550350625 * (917477693624304312661211319021019712258002601342343416024831957568106610389158014104587858487497773635725318997710667037481865052160000000000000000000000 : Int) = (91637872449448257961721157357859224084820600731875994923955827537801527243777037371640079853986080345254646952605392076117609716464000047 : Int) * 920656381912650454378814142943565304742493373799674516804299167585439262520364830315208693608537104708948757640066885403069820378730832040309906005859375 * (339966429082284831277056 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogP6) / ((1 : Rat) - (q11EdgeS003G026082P00LogY ^ 2))) = N3.frac (91637872449448257961721157357859224084820600731875994923955827537801527243777037371640079853986080345254646952605392076117609716464000047) (917477693624304312661211319021019712258002601342343416024831957568106610389158014104587858487497773635725318997710667037481865052160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (917477693624304312661211319021019712258002601342343416024831957568106610389158014104587858487497773635725318997710667037481865052160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (458738846812152156330605659510509856129001300671171708012415978784053305194579007052293929243748886817862659498855333518740932526080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (91637872449448257961721157357859224084820600731875994923955827537801527243777037371640079853986080345254646952605392076117609716464000047 : Int) * (458738846812152156330605659510509856129001300671171708012415978784053305194579007052293929243748886817862659498855333518740932526080000000000000000000000 : Int) = (91637872449448257961721157357859224084820600731875994923955827537801527243777037371640079853986080345254646952605392076117609716464000047 : Int) * 1 * 917477693624304312661211319021019712258002601342343416024831957568106610389158014104587858487497773635725318997710667037481865052160000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogP6) / ((1 : Rat) - (q11EdgeS003G026082P00LogY ^ 2)))) = N3.frac (91637872449448257961721157357859224084820600731875994923955827537801527243777037371640079853986080345254646952605392076117609716464000047) (458738846812152156330605659510509856129001300671171708012415978784053305194579007052293929243748886817862659498855333518740932526080000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G026082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G026082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G026082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G026082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1236790664125 : Int) * 274877906944 - (309197666031 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G026082P00LogUp - q11EdgeS003G026082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1236790664124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (309197666031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1236790664124 : Int) = (1 : Int) * 1099511627776 * (309197666031 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G026082P00LogUp - q11EdgeS003G026082P00LogDown) / q11EdgeS003G026082P00LogDown) = N3.frac (1) (1236790664124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1870220078488256100912984150172017519405320410348162615146035148774845050835265288904010290939603437240393141460758368968963623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (458738846812152156330605659510509856129001300671171708012415978784053305194579007052293929243748886817862659498855333518740932526080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (105968673613607148112369907346927776765799300455040664550868091099116313499947750629079897655305992854926274344235582042829155413524480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((220038394228215252292424054200267623217570889521523748632902294332269604789903526425461620327917771754721666364567715837669979172488 : Int) * 458738846812152156330605659510509856129001300671171708012415978784053305194579007052293929243748886817862659498855333518740932526080000000000000000000000 - (91637872449448257961721157357859224084820600731875994923955827537801527243777037371640079853986080345254646952605392076117609716464000047 : Int) * 1870220078488256100912984150172017519405320410348162615146035148774845050835265288904010290939603437240393141460758368968963623046875) * (105968673613607148112369907346927776765799300455040664550868091099116313499947750629079897655305992854926274344235582042829155413524480000000000000000000000 : Int) = (12467611191127707583106879890446463430567444610640034898839063902656633738794711679258308611226145286490114048414928649866955845127012275908020276672795031 : Int) * 1870220078488256100912984150172017519405320410348162615146035148774845050835265288904010290939603437240393141460758368968963623046875 * 458738846812152156330605659510509856129001300671171708012415978784053305194579007052293929243748886817862659498855333518740932526080000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogP6) / ((1 : Rat) - (q11EdgeS003G026082P00LogY ^ 2))))) = N3.frac (12467611191127707583106879890446463430567444610640034898839063902656633738794711679258308611226145286490114048414928649866955845127012275908020276672795031) (105968673613607148112369907346927776765799300455040664550868091099116313499947750629079897655305992854926274344235582042829155413524480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G026082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (105968673613607148112369907346927776765799300455040664550868091099116313499947750629079897655305992854926274344235582042829155413524480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (105968673613607148112369907346927776765799300455040664550868091099116313499947750629079897655305992854926274344235582042829155413524480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((12467611191127707583106879890446463430567444610640034898839063902656633738794711679258308611226145286490114048414928649866955845127012275908020276672795031 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 105968673613607148112369907346927776765799300455040664550868091099116313499947750629079897655305992854926274344235582042829155413524480000000000000000000000) * (105968673613607148112369907346927776765799300455040664550868091099116313499947750629079897655305992854926274344235582042829155413524480000000000000000000000 : Int) = (159371385877025439737130604781742834197404246774363127409599219315834053340657794227039457598820666636704720349573582307970335953085587370030311356880851351 : Int) * 105968673613607148112369907346927776765799300455040664550868091099116313499947750629079897655305992854926274344235582042829155413524480000000000000000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogP6) / ((1 : Rat) - (q11EdgeS003G026082P00LogY ^ 2))))) + ((q11EdgeS003G026082P00LogK : Rat) * L2.lo)) = N3.frac (159371385877025439737130604781742834197404246774363127409599219315834053340657794227039457598820666636704720349573582307970335953085587370030311356880851351) (105968673613607148112369907346927776765799300455040664550868091099116313499947750629079897655305992854926274344235582042829155413524480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1870220078488256100912984150172017519405320410348162615146035148774845050835265288904010290939603437240393141460758368968963623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (458738846812152156330605659510509856129001300671171708012415978784053305194579007052293929243748886817862659498855333518740932526080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (21193734722721429622473981469385555353159860091008132910173618219823262699989550125815979531061198570985254868847116408565831082704896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((220038394228215252292424054200267623217570889521523748632902294332269604789903526425461620327917771754721666364567715837669979172488 : Int) * 458738846812152156330605659510509856129001300671171708012415978784053305194579007052293929243748886817862659498855333518740932526080000000000000000000000 + (91637872449448257961721157357859224084820600731875994923955827537801527243777037371640079853986080345254646952605392076117609716464000047 : Int) * 1870220078488256100912984150172017519405320410348162615146035148774845050835265288904010290939603437240393141460758368968963623046875) * (21193734722721429622473981469385555353159860091008132910173618219823262699989550125815979531061198570985254868847116408565831082704896000000000000000000000 : Int) = (2493522238225549983960790307108328349148428788320312417191320405873257721277406828712779047243482196841401317996809631502769589763630288448741856608163349 : Int) * 1870220078488256100912984150172017519405320410348162615146035148774845050835265288904010290939603437240393141460758368968963623046875 * 458738846812152156330605659510509856129001300671171708012415978784053305194579007052293929243748886817862659498855333518740932526080000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogP6) / ((1 : Rat) - (q11EdgeS003G026082P00LogY ^ 2))))) = N3.frac (2493522238225549983960790307108328349148428788320312417191320405873257721277406828712779047243482196841401317996809631502769589763630288448741856608163349) (21193734722721429622473981469385555353159860091008132910173618219823262699989550125815979531061198570985254868847116408565831082704896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (21193734722721429622473981469385555353159860091008132910173618219823262699989550125815979531061198570985254868847116408565831082704896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1236790664124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (21193734722721429622473981469385555353159860091008132910173618219823262699989550125815979531061198570985254868847116408565831082704896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2493522238225549983960790307108328349148428788320312417191320405873257721277406828712779047243482196841401317996809631502769589763630288448741856608163349 : Int) * 1236790664124 + (1 : Int) * 21193734722721429622473981469385555353159860091008132910173618219823262699989550125815979531061198570985254868847116408565831082704896000000000000000000000) * (21193734722721429622473981469385555353159860091008132910173618219823262699989550125815979531061198570985254868847116408565831082704896000000000000000000000 : Int) = (2493522238242686056650773481665115000170839813430040196457126610472174105763922997162496213962045857391445140661677209172650462002734288448741856608163349 : Int) * 21193734722721429622473981469385555353159860091008132910173618219823262699989550125815979531061198570985254868847116408565831082704896000000000000000000000 * 1236790664124 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogP6) / ((1 : Rat) - (q11EdgeS003G026082P00LogY ^ 2))))) + ((q11EdgeS003G026082P00LogUp - q11EdgeS003G026082P00LogDown) / q11EdgeS003G026082P00LogDown)) = N3.frac (2493522238242686056650773481665115000170839813430040196457126610472174105763922997162496213962045857391445140661677209172650462002734288448741856608163349) (21193734722721429622473981469385555353159860091008132910173618219823262699989550125815979531061198570985254868847116408565831082704896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G026082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (21193734722721429622473981469385555353159860091008132910173618219823262699989550125815979531061198570985254868847116408565831082704896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4238746944544285924494796293877111070631972018201626582034723643964652539997910025163195906212239714197050973769423281713166216540979200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2493522238242686056650773481665115000170839813430040196457126610472174105763922997162496213962045857391445140661677209172650462002734288448741856608163349 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 21193734722721429622473981469385555353159860091008132910173618219823262699989550125815979531061198570985254868847116408565831082704896000000000000000000000) * (4238746944544285924494796293877111070631972018201626582034723643964652539997910025163195906212239714197050973769423281713166216540979200000000000000000000 : Int) = (6374855435084446497499581185873966402556629641822685961863095482657934858391377348631674507376185845537199671991106067587059398666428708018066346963036881 : Int) * 21193734722721429622473981469385555353159860091008132910173618219823262699989550125815979531061198570985254868847116408565831082704896000000000000000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogP6) / ((1 : Rat) - (q11EdgeS003G026082P00LogY ^ 2))))) + ((q11EdgeS003G026082P00LogUp - q11EdgeS003G026082P00LogDown) / q11EdgeS003G026082P00LogDown)) + ((q11EdgeS003G026082P00LogK : Rat) * L2.hi)) = N3.frac (6374855435084446497499581185873966402556629641822685961863095482657934858391377348631674507376185845537199671991106067587059398666428708018066346963036881) (4238746944544285924494796293877111070631972018201626582034723643964652539997910025163195906212239714197050973769423281713166216540979200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (105968673613607148112369907346927776765799300455040664550868091099116313499947750629079897655305992854926274344235582042829155413524480000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1653608429086 : Int) * 105968673613607148112369907346927776765799300455040664550868091099116313499947750629079897655305992854926274344235582042829155413524480000000000000000000000 ≤ (159371385877025439737130604781742834197404246774363127409599219315834053340657794227039457598820666636704720349573582307970335953085587370030311356880851351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41283462298132118588781888619750928157681325632048057718254750234567512321731906487245994156485485504455609576388568060342447662069198464164127022698725376 rfl
  have hInt114 : (159371385877025439737130604781742834197404246774363127409599219315834053340657794227039457598820666636704720349573582307970335953085587370030311356880851351 : Int) * 1099511627776 < ((1653608429086 : Int)+1) * 105968673613607148112369907346927776765799300455040664550868091099116313499947750629079897655305992854926274344235582042829155413524480000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64685211315475029523588018727176848608117974822992606832613340864548801178215844141833903498820507350470664767847013982486707751455281535835872977301274623 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogP6) / ((1 : Rat) - (q11EdgeS003G026082P00LogY ^ 2))))) + ((q11EdgeS003G026082P00LogK : Rat) * L2.lo))) = N3.frac (1653608429086) 1099511627776 := root129_rdn_cert (1653608429086 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4238746944544285924494796293877111070631972018201626582034723643964652539997910025163195906212239714197050973769423281713166216540979200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1653608429088 : Int)-1) * 4238746944544285924494796293877111070631972018201626582034723643964652539997910025163195906212239714197050973769423281713166216540979200000000000000000000 < (6374855435084446497499581185873966402556629641822685961863095482657934858391377348631674507376185845537199671991106067587059398666428708018066346963036881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1182715779740829934349982323022796165500586345935870816772959930746930503386460597741919599638004208754631539644910561676862524858761565294675132632006655 rfl
  have hInt118 : (6374855435084446497499581185873966402556629641822685961863095482657934858391377348631674507376185845537199671991106067587059398666428708018066346963036881 : Int) * 1099511627776 ≤ (1653608429088 : Int) * 4238746944544285924494796293877111070631972018201626582034723643964652539997910025163195906212239714197050973769423281713166216540979200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3056031164803455990144813970854314905131385672265755765261763713217722036611449427421276306574235505442419434124512720036303691682217634705324867367993344 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogP6) / ((1 : Rat) - (q11EdgeS003G026082P00LogY ^ 2))))) + ((q11EdgeS003G026082P00LogUp - q11EdgeS003G026082P00LogDown) / q11EdgeS003G026082P00LogDown)) + ((q11EdgeS003G026082P00LogK : Rat) * L2.hi))) = N3.frac (1653608429088) 1099511627776 := root129_rup_cert (1653608429088 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G026082P00LogPositive.lo = N3.frac (826804214543) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G026082P00LogPositive.hi = N3.frac (51675263409) (34359738368) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1653608429086 : Int) * 549755813888 = (826804214543 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogP6) / ((1 : Rat) - (q11EdgeS003G026082P00LogY ^ 2))))) + ((q11EdgeS003G026082P00LogK : Rat) * L2.lo))) = q11EdgeS003G026082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1653608429088 : Int) * 34359738368 = (51675263409 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P00LogY * q11EdgeS003G026082P00LogP6) / ((1 : Rat) - (q11EdgeS003G026082P00LogY ^ 2))))) + ((q11EdgeS003G026082P00LogUp - q11EdgeS003G026082P00LogDown) / q11EdgeS003G026082P00LogDown)) + ((q11EdgeS003G026082P00LogK : Rat) * L2.hi))) = q11EdgeS003G026082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G026082P00LogValue : QI := ⟨((826804214543 : Rat) / 549755813888), ((51675263409 : Rat) / 34359738368)⟩
theorem q11EdgeS003G026082P00LogValue_exact : logI q11EdgeS003G026082P00LogArgument = q11EdgeS003G026082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G026082P00LogArgument q11EdgeS003G026082P00LogK q11EdgeS003G026082P00LogPositive q11EdgeS003G026082P00LogValue q11EdgeS003G026082P00LogK_exact q11EdgeS003G026082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P00LogArgument = N3.frac (463365070169665913844269186484831948724081) (102983329623854696771278350610002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102983329623854696771278350610002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102983329623854696771278350610002024999999 rfl
  have hInt7 : (0 : Int) * 102983329623854696771278350610002025000000 < (463365070169665913844269186484831948724081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 463365070169665913844269186484831948724080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G026082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082P00LogPositive.lo = N3.frac (826804214543) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G026082P00LogPositive.hi = N3.frac (51675263409) (34359738368) := rfl
  have hBridge11 : q11EdgeS003G026082P00LogValue.lo = N3.frac (826804214543) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G026082P00LogValue.hi = N3.frac (51675263409) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (826804214543 : Int) * 549755813888 = (826804214543 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G026082P00LogPositive.lo = q11EdgeS003G026082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51675263409 : Int) * 34359738368 = (51675263409 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS003G026082P00LogPositive.hi = q11EdgeS003G026082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G026082P00AtanMagnitude : Rat := ((670509254695901286759 : Rat) / 117398507387500000000)
def q11EdgeS003G026082P00AtanReduced : Rat := ((117398507387500000000 : Rat) / 670509254695901286759)
def q11EdgeS003G026082P00AtanRatio : Rat := ((-200915225145901286759 : Rat) / 2799435526171105147036)
def q11EdgeS003G026082P00AtanDown : Rat := ((-38531175 : Rat) / 536870912)
def q11EdgeS003G026082P00AtanUp : Rat := ((-78911846399 : Rat) / 1099511627776)
def q11EdgeS003G026082P00AtanIndex : Nat := 1
theorem q11EdgeS003G026082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G026082P00AtanArgument = q11EdgeS003G026082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G026082P00AtanArgument = N3.frac (670509254695901286759) (117398507387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (0 : Int) * 117398507387500000000 ≤ (670509254695901286759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 670509254695901286759 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G026082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G026082P00AtanMagnitude = N3.frac (670509254695901286759) (117398507387500000000) := rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (670509254695901286759 : Int) * 117398507387500000000 = (670509254695901286759 : Int) * 117398507387500000000 := rfl
  have hBridge11 : q11EdgeS003G026082P00AtanArgument = q11EdgeS003G026082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G026082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G026082P00AtanMagnitude = q11EdgeS003G026082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G026082P00AtanMagnitude = N3.frac (670509254695901286759) (117398507387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (1 : Int) * 117398507387500000000 < (670509254695901286759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 553110747308401286758 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G026082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (670509254695901286759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (670509254695901286759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 117398507387500000000 * (670509254695901286759 : Int) = (117398507387500000000 : Int) * 1 * (670509254695901286759 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G026082P00AtanMagnitude) = N3.frac (117398507387500000000) (670509254695901286759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G026082P00AtanReduced = N3.frac (117398507387500000000) (670509254695901286759) := rfl
  have hInt14 : (670509254695901286759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (670509254695901286759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (117398507387500000000 : Int) * 670509254695901286759 = (117398507387500000000 : Int) * 670509254695901286759 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G026082P00AtanMagnitude) = q11EdgeS003G026082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G026082P00AtanIndex_exact : atIdx q11EdgeS003G026082P00AtanReduced = q11EdgeS003G026082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G026082P00AtanReduced = N3.frac (117398507387500000000) (670509254695901286759) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (670509254695901286759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 670509254695901286758 rfl
  have hInt12 : (1 : Int) * 670509254695901286759 ≤ (117398507387500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268678804404098713241 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G026082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (670509254695901286759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 670509254695901286758 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (117398507387500000000 : Int) * 8 < (3 : Int) * 670509254695901286759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1072339704987703860276 rfl
  have hBridge25 : q11EdgeS003G026082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G026082P00AtanIndex]
theorem q11EdgeS003G026082P00AtanRatio_exact : (q11EdgeS003G026082P00AtanReduced - (q11EdgeS003G026082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G026082P00AtanReduced * ((q11EdgeS003G026082P00AtanIndex : Rat) / 4)) = q11EdgeS003G026082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G026082P00AtanReduced = N3.frac (117398507387500000000) (670509254695901286759) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G026082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G026082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G026082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G026082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (670509254695901286759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2682037018783605147036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((117398507387500000000 : Int) * 4 - (1 : Int) * 670509254695901286759) * (2682037018783605147036 : Int) = (-200915225145901286759 : Int) * 670509254695901286759 * 4 := rfl
  have hBridge16 : (q11EdgeS003G026082P00AtanReduced - ((q11EdgeS003G026082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-200915225145901286759) (2682037018783605147036) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (670509254695901286759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (670509254695901286759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117398507387500000000 : Int) * (1 : Int) * (670509254695901286759 : Int) = (29349626846875000000 : Int) * 670509254695901286759 * 4 := rfl
  have hBridge22 : (q11EdgeS003G026082P00AtanReduced * ((q11EdgeS003G026082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (29349626846875000000) (670509254695901286759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (670509254695901286759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (670509254695901286759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 670509254695901286759 + (29349626846875000000 : Int) * 1) * (670509254695901286759 : Int) = (699858881542776286759 : Int) * 1 * 670509254695901286759 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G026082P00AtanReduced * ((q11EdgeS003G026082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (699858881542776286759) (670509254695901286759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2682037018783605147036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (670509254695901286759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2799435526171105147036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (699858881542776286759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-200915225145901286759 : Int) * 670509254695901286759 * (2799435526171105147036 : Int) = (-200915225145901286759 : Int) * 2682037018783605147036 * (699858881542776286759 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082P00AtanReduced - ((q11EdgeS003G026082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082P00AtanReduced * ((q11EdgeS003G026082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-200915225145901286759) (2799435526171105147036) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G026082P00AtanRatio = N3.frac (-200915225145901286759) (2799435526171105147036) := rfl
  have hInt35 : (2799435526171105147036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2799435526171105147036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-200915225145901286759 : Int) * 2799435526171105147036 = (-200915225145901286759 : Int) * 2799435526171105147036 := rfl
  have hBridge38 : ((q11EdgeS003G026082P00AtanReduced - ((q11EdgeS003G026082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082P00AtanReduced * ((q11EdgeS003G026082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G026082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G026082P00AtanDown_exact : rdn q11EdgeS003G026082P00AtanRatio = q11EdgeS003G026082P00AtanDown := by
  have hBridge1 : q11EdgeS003G026082P00AtanRatio = N3.frac (-200915225145901286759) (2799435526171105147036) := rfl
  have hInt2 : 0 < (2799435526171105147036 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-78911846400 : Int) * 2799435526171105147036 ≤ (-200915225145901286759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2765978582153201852416 rfl
  have hInt4 : (-200915225145901286759 : Int) * 1099511627776 < ((-78911846400 : Int)+1) * 2799435526171105147036 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33456944017903294619 rfl
  have hBridge5 : (rdn q11EdgeS003G026082P00AtanRatio) = N3.frac (-78911846400) 1099511627776 := root129_rdn_cert (-78911846400 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082P00AtanDown = N3.frac (-38531175) (536870912) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-78911846400 : Int) * 536870912 = (-38531175 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G026082P00AtanRatio) = q11EdgeS003G026082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G026082P00AtanUp_exact : rup q11EdgeS003G026082P00AtanRatio = q11EdgeS003G026082P00AtanUp := by
  have hBridge1 : q11EdgeS003G026082P00AtanRatio = N3.frac (-200915225145901286759) (2799435526171105147036) := rfl
  have hInt2 : 0 < (2799435526171105147036 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-78911846399 : Int)-1) * 2799435526171105147036 < (-200915225145901286759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2765978582153201852415 rfl
  have hInt4 : (-200915225145901286759 : Int) * 1099511627776 ≤ (-78911846399 : Int) * 2799435526171105147036 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33456944017903294620 rfl
  have hBridge5 : (rup q11EdgeS003G026082P00AtanRatio) = N3.frac (-78911846399) 1099511627776 := root129_rup_cert (-78911846399 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082P00AtanUp = N3.frac (-78911846399) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-78911846399 : Int) * 1099511627776 = (-78911846399 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G026082P00AtanRatio) = q11EdgeS003G026082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G026082P00AtanH0 : Rat := ((152913368327891958075489030176989190246199195397908512838317528839028516961614165879336873 : Rat) / (77 * 2 ^ 290))
def q11EdgeS003G026082P00AtanH1 : Rat := ((529798061773773200471848482629884525911784335670048793012586614789256917 : Rat) / (231 * 2 ^ 232))
def q11EdgeS003G026082P00AtanH2 : Rat := ((1837027059492018514794014355128921611386994904857024493 : Rat) / (385 * 2 ^ 174))
def q11EdgeS003G026082P00AtanH3 : Rat := ((910198569024436169799304045017791271 : Rat) / (77 * 2 ^ 116))
def q11EdgeS003G026082P00AtanH4 : Rat := ((3157172274646903559 : Rat) / 28534807239019462656)
def q11EdgeS003G026082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082P00AtanP1 : Rat := ((1484651446880625 : Rat) / 288230376151711744)
def q11EdgeS003G026082P00AtanP2 : Rat := ((2204189918724733276043000390625 : Rat) / (1 * 2 ^ 116))
def q11EdgeS003G026082P00AtanP3 : Rat := ((3272453752034362481418525929335338312744140625 : Rat) / (1 * 2 ^ 174))
def q11EdgeS003G026082P00AtanP4 : Rat := ((4858453197807746285111423112375393241435720908593902587890625 : Rat) / (1 * 2 ^ 232))
def q11EdgeS003G026082P00AtanP5 : Rat := ((7213109569727069899511249167232195049051750836235703029025463962554931640625 : Rat) / (1 * 2 ^ 290))
def q11EdgeS003G026082P00AtanP6 : Rat := ((10708953559203776766493351699654667995222574572920243779029301022763618316709995269775390625 : Rat) / (1 * 2 ^ 348))
theorem q11EdgeS003G026082P00AtanH6_exact : hsum (-q11EdgeS003G026082P00AtanDown ^ 2) 6 0 = q11EdgeS003G026082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G026082P00AtanDown = N3.frac (-38531175) (536870912) := rfl
  have hInt2 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38531175 : Int) * (-38531175 : Int) * (288230376151711744 : Int) = (1484651446880625 : Int) * 536870912 * 536870912 := rfl
  have hBridge6 : (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) = N3.frac (1484651446880625) (288230376151711744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P00AtanDown ^ 2) = (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) := pow_two q11EdgeS003G026082P00AtanDown
  have hBridge8 : (q11EdgeS003G026082P00AtanDown ^ 2) = N3.frac (1484651446880625) (288230376151711744) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P00AtanDown ^ 2)) = N3.frac (-1484651446880625) (288230376151711744) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1484651446880625) (288230376151711744))
  have hBridge10 : q11EdgeS003G026082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G026082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G026082P00AtanH5_exact : hsum (-q11EdgeS003G026082P00AtanDown ^ 2) 5 1 = q11EdgeS003G026082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G026082P00AtanDown = N3.frac (-38531175) (536870912) := rfl
  have hInt2 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38531175 : Int) * (-38531175 : Int) * (288230376151711744 : Int) = (1484651446880625 : Int) * 536870912 * 536870912 := rfl
  have hBridge6 : (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) = N3.frac (1484651446880625) (288230376151711744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P00AtanDown ^ 2) = (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) := pow_two q11EdgeS003G026082P00AtanDown
  have hBridge8 : (q11EdgeS003G026082P00AtanDown ^ 2) = N3.frac (1484651446880625) (288230376151711744) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P00AtanDown ^ 2)) = N3.frac (-1484651446880625) (288230376151711744) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1484651446880625) (288230376151711744))
  have hBridge10 : q11EdgeS003G026082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1484651446880625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 288230376151711744 * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P00AtanDown ^ 2)) * q11EdgeS003G026082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082P00AtanDown ^ 2)) * q11EdgeS003G026082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082P00AtanDown ^ 2)) * q11EdgeS003G026082P00AtanH6)) = q11EdgeS003G026082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P00AtanDown ^ 2) 5 0 q11EdgeS003G026082P00AtanH6 q11EdgeS003G026082P00AtanH5 q11EdgeS003G026082P00AtanH6_exact hBridge33
theorem q11EdgeS003G026082P00AtanH4_exact : hsum (-q11EdgeS003G026082P00AtanDown ^ 2) 4 2 = q11EdgeS003G026082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G026082P00AtanDown = N3.frac (-38531175) (536870912) := rfl
  have hInt2 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38531175 : Int) * (-38531175 : Int) * (288230376151711744 : Int) = (1484651446880625 : Int) * 536870912 * 536870912 := rfl
  have hBridge6 : (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) = N3.frac (1484651446880625) (288230376151711744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P00AtanDown ^ 2) = (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) := pow_two q11EdgeS003G026082P00AtanDown
  have hBridge8 : (q11EdgeS003G026082P00AtanDown ^ 2) = N3.frac (1484651446880625) (288230376151711744) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P00AtanDown ^ 2)) = N3.frac (-1484651446880625) (288230376151711744) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1484651446880625) (288230376151711744))
  have hBridge10 : q11EdgeS003G026082P00AtanH4 = N3.frac (3157172274646903559) (28534807239019462656) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3170534137668829184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1484651446880625 : Int) * (1 : Int) * (3170534137668829184 : Int) = (-1484651446880625 : Int) * 288230376151711744 * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P00AtanDown ^ 2)) * q11EdgeS003G026082P00AtanH5) = N3.frac (-1484651446880625) (3170534137668829184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3170534137668829184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (28534807239019462656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 3170534137668829184 + (-1484651446880625 : Int) * 9) * (28534807239019462656 : Int) = (3157172274646903559 : Int) * 9 * 3170534137668829184 := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082P00AtanDown ^ 2)) * q11EdgeS003G026082P00AtanH5)) = N3.frac (3157172274646903559) (28534807239019462656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (28534807239019462656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28534807239019462656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3157172274646903559 : Int) * 28534807239019462656 = (3157172274646903559 : Int) * 28534807239019462656 := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082P00AtanDown ^ 2)) * q11EdgeS003G026082P00AtanH5)) = q11EdgeS003G026082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P00AtanDown ^ 2) 4 1 q11EdgeS003G026082P00AtanH5 q11EdgeS003G026082P00AtanH4 q11EdgeS003G026082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6619441c5b115636 : q11EdgeS003G026082P00AtanH3 = N3.frac (910198569024436169799304045017791271) (((77 * 2 ^ 116 : Nat) : Int)) := by simp only [q11EdgeS003G026082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P00AtanH3_exact : hsum (-q11EdgeS003G026082P00AtanDown ^ 2) 3 3 = q11EdgeS003G026082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G026082P00AtanDown = N3.frac (-38531175) (536870912) := rfl
  have hInt2 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38531175 : Int) * (-38531175 : Int) * (288230376151711744 : Int) = (1484651446880625 : Int) * 536870912 * 536870912 := rfl
  have hBridge6 : (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) = N3.frac (1484651446880625) (288230376151711744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P00AtanDown ^ 2) = (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) := pow_two q11EdgeS003G026082P00AtanDown
  have hBridge8 : (q11EdgeS003G026082P00AtanDown ^ 2) = N3.frac (1484651446880625) (288230376151711744) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P00AtanDown ^ 2)) = N3.frac (-1484651446880625) (288230376151711744) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1484651446880625) (288230376151711744))
  have hBridge10 : q11EdgeS003G026082P00AtanH3 = N3.frac (910198569024436169799304045017791271) (((77 * 2 ^ 116 : Nat) : Int)) := root158SharedFracBridge_6619441c5b115636
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P00AtanH4 = N3.frac (3157172274646903559) (28534807239019462656) := rfl
  have hInt20 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28534807239019462656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 116 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 116 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1484651446880625 : Int) * (3157172274646903559 : Int) * (((11 * 2 ^ 116 : Nat) : Int) : Int) = (-520811153956213260294758417849375 : Int) * 288230376151711744 * 28534807239019462656 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P00AtanDown ^ 2)) * q11EdgeS003G026082P00AtanH4) = N3.frac (-520811153956213260294758417849375) (((11 * 2 ^ 116 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 116 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 116 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 116 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 116 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 116 : Nat) : Int) + (-520811153956213260294758417849375 : Int) * 7) * (((77 * 2 ^ 116 : Nat) : Int) : Int) = (910198569024436169799304045017791271 : Int) * 7 * ((11 * 2 ^ 116 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082P00AtanDown ^ 2)) * q11EdgeS003G026082P00AtanH4)) = N3.frac (910198569024436169799304045017791271) (((77 * 2 ^ 116 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 116 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 116 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 116 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 116 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (910198569024436169799304045017791271 : Int) * ((77 * 2 ^ 116 : Nat) : Int) = (910198569024436169799304045017791271 : Int) * ((77 * 2 ^ 116 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082P00AtanDown ^ 2)) * q11EdgeS003G026082P00AtanH4)) = q11EdgeS003G026082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P00AtanDown ^ 2) 3 2 q11EdgeS003G026082P00AtanH4 q11EdgeS003G026082P00AtanH3 q11EdgeS003G026082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_54952258fb5ffad2 : q11EdgeS003G026082P00AtanH2 = N3.frac (1837027059492018514794014355128921611386994904857024493) (((385 * 2 ^ 174 : Nat) : Int)) := by simp only [q11EdgeS003G026082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P00AtanH2_exact : hsum (-q11EdgeS003G026082P00AtanDown ^ 2) 2 4 = q11EdgeS003G026082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G026082P00AtanDown = N3.frac (-38531175) (536870912) := rfl
  have hInt2 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38531175 : Int) * (-38531175 : Int) * (288230376151711744 : Int) = (1484651446880625 : Int) * 536870912 * 536870912 := rfl
  have hBridge6 : (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) = N3.frac (1484651446880625) (288230376151711744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P00AtanDown ^ 2) = (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) := pow_two q11EdgeS003G026082P00AtanDown
  have hBridge8 : (q11EdgeS003G026082P00AtanDown ^ 2) = N3.frac (1484651446880625) (288230376151711744) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P00AtanDown ^ 2)) = N3.frac (-1484651446880625) (288230376151711744) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1484651446880625) (288230376151711744))
  have hBridge10 : q11EdgeS003G026082P00AtanH2 = N3.frac (1837027059492018514794014355128921611386994904857024493) (((385 * 2 ^ 174 : Nat) : Int)) := root158SharedFracBridge_54952258fb5ffad2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P00AtanH3 = N3.frac (910198569024436169799304045017791271) (((77 * 2 ^ 116 : Nat) : Int)) := root158SharedFracBridge_6619441c5b115636
  have hInt20 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((77 * 2 ^ 116 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 116 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 174 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 174 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1484651446880625 : Int) * (910198569024436169799304045017791271 : Int) * (((77 * 2 ^ 174 : Nat) : Int) : Int) = (-1351327622450803583674382382258825030860120304024375 : Int) * 288230376151711744 * ((77 * 2 ^ 116 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P00AtanDown ^ 2)) * q11EdgeS003G026082P00AtanH3) = N3.frac (-1351327622450803583674382382258825030860120304024375) (((77 * 2 ^ 174 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 174 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 174 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 174 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 174 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 174 : Nat) : Int) + (-1351327622450803583674382382258825030860120304024375 : Int) * 5) * (((385 * 2 ^ 174 : Nat) : Int) : Int) = (1837027059492018514794014355128921611386994904857024493 : Int) * 5 * ((77 * 2 ^ 174 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082P00AtanDown ^ 2)) * q11EdgeS003G026082P00AtanH3)) = N3.frac (1837027059492018514794014355128921611386994904857024493) (((385 * 2 ^ 174 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 174 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 174 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 174 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 174 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (1837027059492018514794014355128921611386994904857024493 : Int) * ((385 * 2 ^ 174 : Nat) : Int) = (1837027059492018514794014355128921611386994904857024493 : Int) * ((385 * 2 ^ 174 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082P00AtanDown ^ 2)) * q11EdgeS003G026082P00AtanH3)) = q11EdgeS003G026082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P00AtanDown ^ 2) 2 3 q11EdgeS003G026082P00AtanH3 q11EdgeS003G026082P00AtanH2 q11EdgeS003G026082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_92c6fbb40c074bb8 : q11EdgeS003G026082P00AtanH1 = N3.frac (529798061773773200471848482629884525911784335670048793012586614789256917) (((231 * 2 ^ 232 : Nat) : Int)) := by simp only [q11EdgeS003G026082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P00AtanH1_exact : hsum (-q11EdgeS003G026082P00AtanDown ^ 2) 1 5 = q11EdgeS003G026082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G026082P00AtanDown = N3.frac (-38531175) (536870912) := rfl
  have hInt2 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38531175 : Int) * (-38531175 : Int) * (288230376151711744 : Int) = (1484651446880625 : Int) * 536870912 * 536870912 := rfl
  have hBridge6 : (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) = N3.frac (1484651446880625) (288230376151711744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P00AtanDown ^ 2) = (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) := pow_two q11EdgeS003G026082P00AtanDown
  have hBridge8 : (q11EdgeS003G026082P00AtanDown ^ 2) = N3.frac (1484651446880625) (288230376151711744) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P00AtanDown ^ 2)) = N3.frac (-1484651446880625) (288230376151711744) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1484651446880625) (288230376151711744))
  have hBridge10 : q11EdgeS003G026082P00AtanH1 = N3.frac (529798061773773200471848482629884525911784335670048793012586614789256917) (((231 * 2 ^ 232 : Nat) : Int)) := root158SharedFracBridge_92c6fbb40c074bb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P00AtanH2 = N3.frac (1837027059492018514794014355128921611386994904857024493) (((385 * 2 ^ 174 : Nat) : Int)) := root158SharedFracBridge_54952258fb5ffad2
  have hInt20 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((385 * 2 ^ 174 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 174 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 232 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 232 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1484651446880625 : Int) * (1837027059492018514794014355128921611386994904857024493 : Int) * (((77 * 2 ^ 232 : Nat) : Int) : Int) = (-545468976366737053542572921815477975650351729023657244975916814429625 : Int) * 288230376151711744 * ((385 * 2 ^ 174 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P00AtanDown ^ 2)) * q11EdgeS003G026082P00AtanH2) = N3.frac (-545468976366737053542572921815477975650351729023657244975916814429625) (((77 * 2 ^ 232 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 232 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 232 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 232 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 232 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 232 : Nat) : Int) + (-545468976366737053542572921815477975650351729023657244975916814429625 : Int) * 3) * (((231 * 2 ^ 232 : Nat) : Int) : Int) = (529798061773773200471848482629884525911784335670048793012586614789256917 : Int) * 3 * ((77 * 2 ^ 232 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082P00AtanDown ^ 2)) * q11EdgeS003G026082P00AtanH2)) = N3.frac (529798061773773200471848482629884525911784335670048793012586614789256917) (((231 * 2 ^ 232 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 232 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 232 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 232 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 232 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (529798061773773200471848482629884525911784335670048793012586614789256917 : Int) * ((231 * 2 ^ 232 : Nat) : Int) = (529798061773773200471848482629884525911784335670048793012586614789256917 : Int) * ((231 * 2 ^ 232 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082P00AtanDown ^ 2)) * q11EdgeS003G026082P00AtanH2)) = q11EdgeS003G026082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P00AtanDown ^ 2) 1 4 q11EdgeS003G026082P00AtanH2 q11EdgeS003G026082P00AtanH1 q11EdgeS003G026082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3472b87be4eb1e93 : q11EdgeS003G026082P00AtanH0 = N3.frac (152913368327891958075489030176989190246199195397908512838317528839028516961614165879336873) (((77 * 2 ^ 290 : Nat) : Int)) := by simp only [q11EdgeS003G026082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P00AtanH0_exact : hsum (-q11EdgeS003G026082P00AtanDown ^ 2) 0 6 = q11EdgeS003G026082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G026082P00AtanDown = N3.frac (-38531175) (536870912) := rfl
  have hInt2 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38531175 : Int) * (-38531175 : Int) * (288230376151711744 : Int) = (1484651446880625 : Int) * 536870912 * 536870912 := rfl
  have hBridge6 : (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) = N3.frac (1484651446880625) (288230376151711744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P00AtanDown ^ 2) = (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) := pow_two q11EdgeS003G026082P00AtanDown
  have hBridge8 : (q11EdgeS003G026082P00AtanDown ^ 2) = N3.frac (1484651446880625) (288230376151711744) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P00AtanDown ^ 2)) = N3.frac (-1484651446880625) (288230376151711744) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1484651446880625) (288230376151711744))
  have hBridge10 : q11EdgeS003G026082P00AtanH0 = N3.frac (152913368327891958075489030176989190246199195397908512838317528839028516961614165879336873) (((77 * 2 ^ 290 : Nat) : Int)) := root158SharedFracBridge_3472b87be4eb1e93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P00AtanH1 = N3.frac (529798061773773200471848482629884525911784335670048793012586614789256917) (((231 * 2 ^ 232 : Nat) : Int)) := root158SharedFracBridge_92c6fbb40c074bb8
  have hInt20 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((231 * 2 ^ 232 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 232 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 290 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 290 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1484651446880625 : Int) * (529798061773773200471848482629884525911784335670048793012586614789256917 : Int) * (((77 * 2 ^ 290 : Nat) : Int) : Int) = (-262188486322327708368702252231628504741299047674584133345376044064608118246113784844375 : Int) * 288230376151711744 * ((231 * 2 ^ 232 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P00AtanDown ^ 2)) * q11EdgeS003G026082P00AtanH1) = N3.frac (-262188486322327708368702252231628504741299047674584133345376044064608118246113784844375) (((77 * 2 ^ 290 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 290 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 290 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 290 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 290 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 290 : Nat) : Int) + (-262188486322327708368702252231628504741299047674584133345376044064608118246113784844375 : Int) * 1) * (((77 * 2 ^ 290 : Nat) : Int) : Int) = (152913368327891958075489030176989190246199195397908512838317528839028516961614165879336873 : Int) * 1 * ((77 * 2 ^ 290 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082P00AtanDown ^ 2)) * q11EdgeS003G026082P00AtanH1)) = N3.frac (152913368327891958075489030176989190246199195397908512838317528839028516961614165879336873) (((77 * 2 ^ 290 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 290 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 290 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 290 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 290 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (152913368327891958075489030176989190246199195397908512838317528839028516961614165879336873 : Int) * ((77 * 2 ^ 290 : Nat) : Int) = (152913368327891958075489030176989190246199195397908512838317528839028516961614165879336873 : Int) * ((77 * 2 ^ 290 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082P00AtanDown ^ 2)) * q11EdgeS003G026082P00AtanH1)) = q11EdgeS003G026082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P00AtanDown ^ 2) 0 5 q11EdgeS003G026082P00AtanH1 q11EdgeS003G026082P00AtanH0 q11EdgeS003G026082P00AtanH1_exact hBridge33
theorem q11EdgeS003G026082P00AtanP0_exact : (q11EdgeS003G026082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G026082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G026082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G026082P00AtanP1_exact : (q11EdgeS003G026082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G026082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G026082P00AtanP1 = N3.frac (1484651446880625) (288230376151711744) := rfl
  have hBridge2 : q11EdgeS003G026082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082P00AtanDown = N3.frac (-38531175) (536870912) := rfl
  have hInt4 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38531175 : Int) * (-38531175 : Int) * (288230376151711744 : Int) = (1484651446880625 : Int) * 536870912 * 536870912 := rfl
  have hBridge8 : (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) = N3.frac (1484651446880625) (288230376151711744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P00AtanDown ^ 2) = (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) := pow_two q11EdgeS003G026082P00AtanDown
  have hBridge10 : (q11EdgeS003G026082P00AtanDown ^ 2) = N3.frac (1484651446880625) (288230376151711744) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1484651446880625 : Int) * (288230376151711744 : Int) = (1484651446880625 : Int) * 1 * 288230376151711744 := rfl
  have hBridge15 : (q11EdgeS003G026082P00AtanP0 * (q11EdgeS003G026082P00AtanDown ^ 2)) = N3.frac (1484651446880625) (288230376151711744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1484651446880625 : Int) * 288230376151711744 = (1484651446880625 : Int) * 288230376151711744 := rfl
  have hBridge19 : (q11EdgeS003G026082P00AtanP0 * (q11EdgeS003G026082P00AtanDown ^ 2)) = q11EdgeS003G026082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P00AtanDown ^ 2) 0 q11EdgeS003G026082P00AtanP0 q11EdgeS003G026082P00AtanP1 q11EdgeS003G026082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_716432ccd6944988 : q11EdgeS003G026082P00AtanP2 = N3.frac (2204189918724733276043000390625) (((1 * 2 ^ 116 : Nat) : Int)) := by simp only [q11EdgeS003G026082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P00AtanP2_exact : (q11EdgeS003G026082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G026082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G026082P00AtanP2 = N3.frac (2204189918724733276043000390625) (((1 * 2 ^ 116 : Nat) : Int)) := root158SharedFracBridge_716432ccd6944988
  have hBridge2 : q11EdgeS003G026082P00AtanP1 = N3.frac (1484651446880625) (288230376151711744) := rfl
  have hBridge3 : q11EdgeS003G026082P00AtanDown = N3.frac (-38531175) (536870912) := rfl
  have hInt4 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38531175 : Int) * (-38531175 : Int) * (288230376151711744 : Int) = (1484651446880625 : Int) * 536870912 * 536870912 := rfl
  have hBridge8 : (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) = N3.frac (1484651446880625) (288230376151711744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P00AtanDown ^ 2) = (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) := pow_two q11EdgeS003G026082P00AtanDown
  have hBridge10 : (q11EdgeS003G026082P00AtanDown ^ 2) = N3.frac (1484651446880625) (288230376151711744) := hBridge9.trans hBridge8
  have hInt11 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 116 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 116 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1484651446880625 : Int) * (1484651446880625 : Int) * (((1 * 2 ^ 116 : Nat) : Int) : Int) = (2204189918724733276043000390625 : Int) * 288230376151711744 * 288230376151711744 := rfl
  have hBridge15 : (q11EdgeS003G026082P00AtanP1 * (q11EdgeS003G026082P00AtanDown ^ 2)) = N3.frac (2204189918724733276043000390625) (((1 * 2 ^ 116 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 116 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 116 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 116 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 116 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2204189918724733276043000390625 : Int) * ((1 * 2 ^ 116 : Nat) : Int) = (2204189918724733276043000390625 : Int) * ((1 * 2 ^ 116 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P00AtanP1 * (q11EdgeS003G026082P00AtanDown ^ 2)) = q11EdgeS003G026082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P00AtanDown ^ 2) 1 q11EdgeS003G026082P00AtanP1 q11EdgeS003G026082P00AtanP2 q11EdgeS003G026082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c53c1c9a90dea5cf : q11EdgeS003G026082P00AtanP3 = N3.frac (3272453752034362481418525929335338312744140625) (((1 * 2 ^ 174 : Nat) : Int)) := by simp only [q11EdgeS003G026082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P00AtanP3_exact : (q11EdgeS003G026082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G026082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G026082P00AtanP3 = N3.frac (3272453752034362481418525929335338312744140625) (((1 * 2 ^ 174 : Nat) : Int)) := root158SharedFracBridge_c53c1c9a90dea5cf
  have hBridge2 : q11EdgeS003G026082P00AtanP2 = N3.frac (2204189918724733276043000390625) (((1 * 2 ^ 116 : Nat) : Int)) := root158SharedFracBridge_716432ccd6944988
  have hBridge3 : q11EdgeS003G026082P00AtanDown = N3.frac (-38531175) (536870912) := rfl
  have hInt4 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38531175 : Int) * (-38531175 : Int) * (288230376151711744 : Int) = (1484651446880625 : Int) * 536870912 * 536870912 := rfl
  have hBridge8 : (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) = N3.frac (1484651446880625) (288230376151711744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P00AtanDown ^ 2) = (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) := pow_two q11EdgeS003G026082P00AtanDown
  have hBridge10 : (q11EdgeS003G026082P00AtanDown ^ 2) = N3.frac (1484651446880625) (288230376151711744) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 116 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 116 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 174 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 174 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2204189918724733276043000390625 : Int) * (1484651446880625 : Int) * (((1 * 2 ^ 174 : Nat) : Int) : Int) = (3272453752034362481418525929335338312744140625 : Int) * ((1 * 2 ^ 116 : Nat) : Int) * 288230376151711744 := rfl
  have hBridge15 : (q11EdgeS003G026082P00AtanP2 * (q11EdgeS003G026082P00AtanDown ^ 2)) = N3.frac (3272453752034362481418525929335338312744140625) (((1 * 2 ^ 174 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 174 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 174 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 174 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 174 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3272453752034362481418525929335338312744140625 : Int) * ((1 * 2 ^ 174 : Nat) : Int) = (3272453752034362481418525929335338312744140625 : Int) * ((1 * 2 ^ 174 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P00AtanP2 * (q11EdgeS003G026082P00AtanDown ^ 2)) = q11EdgeS003G026082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P00AtanDown ^ 2) 2 q11EdgeS003G026082P00AtanP2 q11EdgeS003G026082P00AtanP3 q11EdgeS003G026082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4c9b57402c6ecbc5 : q11EdgeS003G026082P00AtanP4 = N3.frac (4858453197807746285111423112375393241435720908593902587890625) (((1 * 2 ^ 232 : Nat) : Int)) := by simp only [q11EdgeS003G026082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P00AtanP4_exact : (q11EdgeS003G026082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G026082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G026082P00AtanP4 = N3.frac (4858453197807746285111423112375393241435720908593902587890625) (((1 * 2 ^ 232 : Nat) : Int)) := root158SharedFracBridge_4c9b57402c6ecbc5
  have hBridge2 : q11EdgeS003G026082P00AtanP3 = N3.frac (3272453752034362481418525929335338312744140625) (((1 * 2 ^ 174 : Nat) : Int)) := root158SharedFracBridge_c53c1c9a90dea5cf
  have hBridge3 : q11EdgeS003G026082P00AtanDown = N3.frac (-38531175) (536870912) := rfl
  have hInt4 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38531175 : Int) * (-38531175 : Int) * (288230376151711744 : Int) = (1484651446880625 : Int) * 536870912 * 536870912 := rfl
  have hBridge8 : (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) = N3.frac (1484651446880625) (288230376151711744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P00AtanDown ^ 2) = (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) := pow_two q11EdgeS003G026082P00AtanDown
  have hBridge10 : (q11EdgeS003G026082P00AtanDown ^ 2) = N3.frac (1484651446880625) (288230376151711744) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 174 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 174 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 232 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 232 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3272453752034362481418525929335338312744140625 : Int) * (1484651446880625 : Int) * (((1 * 2 ^ 232 : Nat) : Int) : Int) = (4858453197807746285111423112375393241435720908593902587890625 : Int) * ((1 * 2 ^ 174 : Nat) : Int) * 288230376151711744 := rfl
  have hBridge15 : (q11EdgeS003G026082P00AtanP3 * (q11EdgeS003G026082P00AtanDown ^ 2)) = N3.frac (4858453197807746285111423112375393241435720908593902587890625) (((1 * 2 ^ 232 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 232 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 232 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 232 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 232 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4858453197807746285111423112375393241435720908593902587890625 : Int) * ((1 * 2 ^ 232 : Nat) : Int) = (4858453197807746285111423112375393241435720908593902587890625 : Int) * ((1 * 2 ^ 232 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P00AtanP3 * (q11EdgeS003G026082P00AtanDown ^ 2)) = q11EdgeS003G026082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P00AtanDown ^ 2) 3 q11EdgeS003G026082P00AtanP3 q11EdgeS003G026082P00AtanP4 q11EdgeS003G026082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b00bb156be0a5f0a : q11EdgeS003G026082P00AtanP5 = N3.frac (7213109569727069899511249167232195049051750836235703029025463962554931640625) (((1 * 2 ^ 290 : Nat) : Int)) := by simp only [q11EdgeS003G026082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P00AtanP5_exact : (q11EdgeS003G026082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G026082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G026082P00AtanP5 = N3.frac (7213109569727069899511249167232195049051750836235703029025463962554931640625) (((1 * 2 ^ 290 : Nat) : Int)) := root158SharedFracBridge_b00bb156be0a5f0a
  have hBridge2 : q11EdgeS003G026082P00AtanP4 = N3.frac (4858453197807746285111423112375393241435720908593902587890625) (((1 * 2 ^ 232 : Nat) : Int)) := root158SharedFracBridge_4c9b57402c6ecbc5
  have hBridge3 : q11EdgeS003G026082P00AtanDown = N3.frac (-38531175) (536870912) := rfl
  have hInt4 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38531175 : Int) * (-38531175 : Int) * (288230376151711744 : Int) = (1484651446880625 : Int) * 536870912 * 536870912 := rfl
  have hBridge8 : (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) = N3.frac (1484651446880625) (288230376151711744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P00AtanDown ^ 2) = (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) := pow_two q11EdgeS003G026082P00AtanDown
  have hBridge10 : (q11EdgeS003G026082P00AtanDown ^ 2) = N3.frac (1484651446880625) (288230376151711744) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 232 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 232 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 290 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 290 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4858453197807746285111423112375393241435720908593902587890625 : Int) * (1484651446880625 : Int) * (((1 * 2 ^ 290 : Nat) : Int) : Int) = (7213109569727069899511249167232195049051750836235703029025463962554931640625 : Int) * ((1 * 2 ^ 232 : Nat) : Int) * 288230376151711744 := rfl
  have hBridge15 : (q11EdgeS003G026082P00AtanP4 * (q11EdgeS003G026082P00AtanDown ^ 2)) = N3.frac (7213109569727069899511249167232195049051750836235703029025463962554931640625) (((1 * 2 ^ 290 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 290 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 290 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 290 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 290 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7213109569727069899511249167232195049051750836235703029025463962554931640625 : Int) * ((1 * 2 ^ 290 : Nat) : Int) = (7213109569727069899511249167232195049051750836235703029025463962554931640625 : Int) * ((1 * 2 ^ 290 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P00AtanP4 * (q11EdgeS003G026082P00AtanDown ^ 2)) = q11EdgeS003G026082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P00AtanDown ^ 2) 4 q11EdgeS003G026082P00AtanP4 q11EdgeS003G026082P00AtanP5 q11EdgeS003G026082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0d83663325055ea1 : q11EdgeS003G026082P00AtanP6 = N3.frac (10708953559203776766493351699654667995222574572920243779029301022763618316709995269775390625) (((1 * 2 ^ 348 : Nat) : Int)) := by simp only [q11EdgeS003G026082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P00AtanP6_exact : (q11EdgeS003G026082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G026082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G026082P00AtanP6 = N3.frac (10708953559203776766493351699654667995222574572920243779029301022763618316709995269775390625) (((1 * 2 ^ 348 : Nat) : Int)) := root158SharedFracBridge_0d83663325055ea1
  have hBridge2 : q11EdgeS003G026082P00AtanP5 = N3.frac (7213109569727069899511249167232195049051750836235703029025463962554931640625) (((1 * 2 ^ 290 : Nat) : Int)) := root158SharedFracBridge_b00bb156be0a5f0a
  have hBridge3 : q11EdgeS003G026082P00AtanDown = N3.frac (-38531175) (536870912) := rfl
  have hInt4 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38531175 : Int) * (-38531175 : Int) * (288230376151711744 : Int) = (1484651446880625 : Int) * 536870912 * 536870912 := rfl
  have hBridge8 : (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) = N3.frac (1484651446880625) (288230376151711744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P00AtanDown ^ 2) = (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanDown) := pow_two q11EdgeS003G026082P00AtanDown
  have hBridge10 : (q11EdgeS003G026082P00AtanDown ^ 2) = N3.frac (1484651446880625) (288230376151711744) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 290 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 290 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (288230376151711744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 348 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 348 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7213109569727069899511249167232195049051750836235703029025463962554931640625 : Int) * (1484651446880625 : Int) * (((1 * 2 ^ 348 : Nat) : Int) : Int) = (10708953559203776766493351699654667995222574572920243779029301022763618316709995269775390625 : Int) * ((1 * 2 ^ 290 : Nat) : Int) * 288230376151711744 := rfl
  have hBridge15 : (q11EdgeS003G026082P00AtanP5 * (q11EdgeS003G026082P00AtanDown ^ 2)) = N3.frac (10708953559203776766493351699654667995222574572920243779029301022763618316709995269775390625) (((1 * 2 ^ 348 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 348 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 348 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 348 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 348 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10708953559203776766493351699654667995222574572920243779029301022763618316709995269775390625 : Int) * ((1 * 2 ^ 348 : Nat) : Int) = (10708953559203776766493351699654667995222574572920243779029301022763618316709995269775390625 : Int) * ((1 * 2 ^ 348 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P00AtanP5 * (q11EdgeS003G026082P00AtanDown ^ 2)) = q11EdgeS003G026082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P00AtanDown ^ 2) 5 q11EdgeS003G026082P00AtanP5 q11EdgeS003G026082P00AtanP6 q11EdgeS003G026082P00AtanP5_exact hBridge19
def q11EdgeS003G026082P00AtanSeries : QI := ⟨((-22077038177606118644289528950360712183943408535906006740130298835100741663861585186003334270105771792208484908947675 : Rat) / (1001 * 2 ^ 377)), ((-22077038177325807038625728089262891612408797850622413860980351072059570291947004017391923500644183207143697822492453 : Rat) / (1001 * 2 ^ 377))⟩
def q11EdgeS003G026082P00AtanShifted : QI := ⟨((25467733169265326401027411756197316583385751211107117434400932944550967838116091207883865015645031101925520066855552860498469952617 : Rat) / (477313995361328125 * 2 ^ 377)), ((25467733169398989390777354947851189537260416732180411877922443574237464095280788828817965887467346387028334905550140274140633785239 : Rat) / (477313995361328125 * 2 ^ 377))⟩
def q11EdgeS003G026082P00AtanPositive : QI := ⟨((205330463355905961806260110887536712795180606736984192694685119689035114050120506348537794708983198592150860852639386868780539944041 : Rat) / (477313995361328125 * 2 ^ 377)), ((205330463356039624796744707555864525455654450407240651627082586016051994116840828426504314716474177330974664034266209742339880936343 : Rat) / (477313995361328125 * 2 ^ 377))⟩
def q11EdgeS003G026082P00AtanValue : QI := ⟨((768264355797 : Rat) / 549755813888), ((384132177899 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_843482ad9bb9f173 : q11EdgeS003G026082P00AtanSeries.lo = N3.frac (-22077038177606118644289528950360712183943408535906006740130298835100741663861585186003334270105771792208484908947675) (((1001 * 2 ^ 377 : Nat) : Int)) := by simp only [q11EdgeS003G026082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53d86e3ec8337fc1 : q11EdgeS003G026082P00AtanSeries.hi = N3.frac (-22077038177325807038625728089262891612408797850622413860980351072059570291947004017391923500644183207143697822492453) (((1001 * 2 ^ 377 : Nat) : Int)) := by simp only [q11EdgeS003G026082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P00AtanSeries_exact : atser q11EdgeS003G026082P00AtanRatio = q11EdgeS003G026082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G026082P00AtanRatio q11EdgeS003G026082P00AtanDown q11EdgeS003G026082P00AtanUp q11EdgeS003G026082P00AtanH0 q11EdgeS003G026082P00AtanP6 q11EdgeS003G026082P00AtanSeries
    q11EdgeS003G026082P00AtanDown_exact q11EdgeS003G026082P00AtanUp_exact q11EdgeS003G026082P00AtanH0_exact q11EdgeS003G026082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P00AtanDown = N3.frac (-38531175) (536870912) := rfl
  have hBridge5 : q11EdgeS003G026082P00AtanUp = N3.frac (-78911846399) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G026082P00AtanH0 = N3.frac (152913368327891958075489030176989190246199195397908512838317528839028516961614165879336873) (((77 * 2 ^ 290 : Nat) : Int)) := root158SharedFracBridge_3472b87be4eb1e93
  have hBridge7 : q11EdgeS003G026082P00AtanP6 = N3.frac (10708953559203776766493351699654667995222574572920243779029301022763618316709995269775390625) (((1 * 2 ^ 348 : Nat) : Int)) := root158SharedFracBridge_0d83663325055ea1
  have hInt8 : 0 < (536870912 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 536870911 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-38531175 : Int) * 1 < (0 : Int) * 536870912 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38531174 rfl
  have hBridge11 : q11EdgeS003G026082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 290 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 290 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 319 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 319 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-38531175 : Int) * (152913368327891958075489030176989190246199195397908512838317528839028516961614165879336873 : Int) * (((77 * 2 ^ 319 : Nat) : Int) : Int) = (-5891931754881462417699331032329851462484594282736007542162959409264154617038423707975757937515775 : Int) * 536870912 * ((77 * 2 ^ 290 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanH0) = N3.frac (-5891931754881462417699331032329851462484594282736007542162959409264154617038423707975757937515775) (((77 * 2 ^ 319 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G026082P00AtanDown) = N3.frac (38531175) (536870912) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-38531175) (536870912))
  have hInt18 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 348 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 348 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (38531175 : Int) * (10708953559203776766493351699654667995222574572920243779029301022763618316709995269775390625 : Int) * (((1 * 2 ^ 377 : Nat) : Int) : Int) = (412628563656553583250689470675941452090820184819740174092439327835783960994358251988887786865234375 : Int) * 536870912 * ((1 * 2 ^ 348 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G026082P00AtanDown) * q11EdgeS003G026082P00AtanP6) = N3.frac (412628563656553583250689470675941452090820184819740174092439327835783960994358251988887786865234375) (((1 * 2 ^ 377 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (412628563656553583250689470675941452090820184819740174092439327835783960994358251988887786865234375 : Int) * 1 * (((13 * 2 ^ 377 : Nat) : Int) : Int) = (412628563656553583250689470675941452090820184819740174092439327835783960994358251988887786865234375 : Int) * ((1 * 2 ^ 377 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G026082P00AtanDown) * q11EdgeS003G026082P00AtanP6) / (13 : Rat)) = N3.frac (412628563656553583250689470675941452090820184819740174092439327835783960994358251988887786865234375) (((13 * 2 ^ 377 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 319 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 319 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-5891931754881462417699331032329851462484594282736007542162959409264154617038423707975757937515775 : Int) * ((13 * 2 ^ 377 : Nat) : Int) - (412628563656553583250689470675941452090820184819740174092439327835783960994358251988887786865234375 : Int) * ((77 * 2 ^ 319 : Nat) : Int)) * (((1001 * 2 ^ 377 : Nat) : Int) : Int) = (-22077038177606118644289528950360712183943408535906006740130298835100741663861585186003334270105771792208484908947675 : Int) * ((77 * 2 ^ 319 : Nat) : Int) * ((13 * 2 ^ 377 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanH0) - (((-q11EdgeS003G026082P00AtanDown) * q11EdgeS003G026082P00AtanP6) / (13 : Rat))) = N3.frac (-22077038177606118644289528950360712183943408535906006740130298835100741663861585186003334270105771792208484908947675) (((1001 * 2 ^ 377 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 319 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 319 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-5891931754881462417699331032329851462484594282736007542162959409264154617038423707975757937515775 : Int) * ((13 * 2 ^ 377 : Nat) : Int) + (412628563656553583250689470675941452090820184819740174092439327835783960994358251988887786865234375 : Int) * ((77 * 2 ^ 319 : Nat) : Int)) * (((1001 * 2 ^ 377 : Nat) : Int) : Int) = (-22077038177606055099490725841108891577764924440922384753821836595113931428205098475273341138934965503489307662853925 : Int) * ((77 * 2 ^ 319 : Nat) : Int) * ((13 * 2 ^ 377 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanH0) + (((-q11EdgeS003G026082P00AtanDown) * q11EdgeS003G026082P00AtanP6) / (13 : Rat))) = N3.frac (-22077038177606055099490725841108891577764924440922384753821836595113931428205098475273341138934965503489307662853925) (((1001 * 2 ^ 377 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-78911846399 : Int) * 536870912 - (-38531175 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 536870912 := rfl
  have hBridge44 : (q11EdgeS003G026082P00AtanUp - q11EdgeS003G026082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-22077038177606055099490725841108891577764924440922384753821836595113931428205098475273341138934965503489307662853925 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 377 : Nat) : Int)) * (((1001 * 2 ^ 377 : Nat) : Int) : Int) = (-22077038177325807038625728089262891612408797850622413860980351072059570291947004017391923500644183207143697822492453 : Int) * ((1001 * 2 ^ 377 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanH0) + (((-q11EdgeS003G026082P00AtanDown) * q11EdgeS003G026082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G026082P00AtanUp - q11EdgeS003G026082P00AtanDown)) = N3.frac (-22077038177325807038625728089262891612408797850622413860980351072059570291947004017391923500644183207143697822492453) (((1001 * 2 ^ 377 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G026082P00AtanSeries.lo = N3.frac (-22077038177606118644289528950360712183943408535906006740130298835100741663861585186003334270105771792208484908947675) (((1001 * 2 ^ 377 : Nat) : Int)) := root158SharedFracBridge_843482ad9bb9f173
  have hBridge53 : q11EdgeS003G026082P00AtanSeries.hi = N3.frac (-22077038177325807038625728089262891612408797850622413860980351072059570291947004017391923500644183207143697822492453) (((1001 * 2 ^ 377 : Nat) : Int)) := root158SharedFracBridge_53d86e3ec8337fc1
  have hInt54 : (((1001 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-22077038177606118644289528950360712183943408535906006740130298835100741663861585186003334270105771792208484908947675 : Int) * ((1001 * 2 ^ 377 : Nat) : Int) = (-22077038177606118644289528950360712183943408535906006740130298835100741663861585186003334270105771792208484908947675 : Int) * ((1001 * 2 ^ 377 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanH0) - (((-q11EdgeS003G026082P00AtanDown) * q11EdgeS003G026082P00AtanP6) / (13 : Rat))) = q11EdgeS003G026082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-22077038177325807038625728089262891612408797850622413860980351072059570291947004017391923500644183207143697822492453 : Int) * ((1001 * 2 ^ 377 : Nat) : Int) = (-22077038177325807038625728089262891612408797850622413860980351072059570291947004017391923500644183207143697822492453 : Int) * ((1001 * 2 ^ 377 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G026082P00AtanDown * q11EdgeS003G026082P00AtanH0) + (((-q11EdgeS003G026082P00AtanDown) * q11EdgeS003G026082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G026082P00AtanUp - q11EdgeS003G026082P00AtanDown)) = q11EdgeS003G026082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_09a35897b93739a2 : q11EdgeS003G026082P00AtanShifted.lo = N3.frac (25467733169265326401027411756197316583385751211107117434400932944550967838116091207883865015645031101925520066855552860498469952617) (((477313995361328125 * 2 ^ 377 : Nat) : Int)) := by simp only [q11EdgeS003G026082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8010df73ed6d38c : q11EdgeS003G026082P00AtanShifted.hi = N3.frac (25467733169398989390777354947851189537260416732180411877922443574237464095280788828817965887467346387028334905550140274140633785239) (((477313995361328125 * 2 ^ 377 : Nat) : Int)) := by simp only [q11EdgeS003G026082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P00AtanShifted_exact : atanS q11EdgeS003G026082P00AtanReduced = q11EdgeS003G026082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G026082P00AtanReduced q11EdgeS003G026082P00AtanRatio q11EdgeS003G026082P00AtanIndex q11EdgeS003G026082P00AtanSeries q11EdgeS003G026082P00AtanShifted
    q11EdgeS003G026082P00AtanIndex_exact q11EdgeS003G026082P00AtanRatio_exact q11EdgeS003G026082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G026082P00AtanSeries.lo = N3.frac (-22077038177606118644289528950360712183943408535906006740130298835100741663861585186003334270105771792208484908947675) (((1001 * 2 ^ 377 : Nat) : Int)) := root158SharedFracBridge_843482ad9bb9f173
  have hBridge9 : q11EdgeS003G026082P00AtanSeries.hi = N3.frac (-22077038177325807038625728089262891612408797850622413860980351072059570291947004017391923500644183207143697822492453) (((1001 * 2 ^ 377 : Nat) : Int)) := root158SharedFracBridge_53d86e3ec8337fc1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 377 : Nat) : Int) + (-22077038177606118644289528950360712183943408535906006740130298835100741663861585186003334270105771792208484908947675 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 377 : Nat) : Int) : Int) = (25467733169265326401027411756197316583385751211107117434400932944550967838116091207883865015645031101925520066855552860498469952617 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 377 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G026082P00AtanSeries.lo) = N3.frac (25467733169265326401027411756197316583385751211107117434400932944550967838116091207883865015645031101925520066855552860498469952617) (((477313995361328125 * 2 ^ 377 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 377 : Nat) : Int) + (-22077038177325807038625728089262891612408797850622413860980351072059570291947004017391923500644183207143697822492453 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 377 : Nat) : Int) : Int) = (25467733169398989390777354947851189537260416732180411877922443574237464095280788828817965887467346387028334905550140274140633785239 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 377 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G026082P00AtanSeries.hi) = N3.frac (25467733169398989390777354947851189537260416732180411877922443574237464095280788828817965887467346387028334905550140274140633785239) (((477313995361328125 * 2 ^ 377 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G026082P00AtanShifted.lo = N3.frac (25467733169265326401027411756197316583385751211107117434400932944550967838116091207883865015645031101925520066855552860498469952617) (((477313995361328125 * 2 ^ 377 : Nat) : Int)) := root158SharedFracBridge_09a35897b93739a2
  have hBridge21 : q11EdgeS003G026082P00AtanShifted.hi = N3.frac (25467733169398989390777354947851189537260416732180411877922443574237464095280788828817965887467346387028334905550140274140633785239) (((477313995361328125 * 2 ^ 377 : Nat) : Int)) := root158SharedFracBridge_a8010df73ed6d38c
  have hInt22 : (((477313995361328125 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (25467733169265326401027411756197316583385751211107117434400932944550967838116091207883865015645031101925520066855552860498469952617 : Int) * ((477313995361328125 * 2 ^ 377 : Nat) : Int) = (25467733169265326401027411756197316583385751211107117434400932944550967838116091207883865015645031101925520066855552860498469952617 : Int) * ((477313995361328125 * 2 ^ 377 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G026082P00AtanSeries.lo) = q11EdgeS003G026082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (25467733169398989390777354947851189537260416732180411877922443574237464095280788828817965887467346387028334905550140274140633785239 : Int) * ((477313995361328125 * 2 ^ 377 : Nat) : Int) = (25467733169398989390777354947851189537260416732180411877922443574237464095280788828817965887467346387028334905550140274140633785239 : Int) * ((477313995361328125 * 2 ^ 377 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G026082P00AtanSeries.hi) = q11EdgeS003G026082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G026082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ae597a684bbf0981 : q11EdgeS003G026082P00AtanPositive.lo = N3.frac (205330463355905961806260110887536712795180606736984192694685119689035114050120506348537794708983198592150860852639386868780539944041) (((477313995361328125 * 2 ^ 377 : Nat) : Int)) := by simp only [q11EdgeS003G026082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e75b4f33b4b1897 : q11EdgeS003G026082P00AtanPositive.hi = N3.frac (205330463356039624796744707555864525455654450407240651627082586016051994116840828426504314716474177330974664034266209742339880936343) (((477313995361328125 * 2 ^ 377 : Nat) : Int)) := by simp only [q11EdgeS003G026082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P00AtanPositive_exact : atanP q11EdgeS003G026082P00AtanMagnitude = q11EdgeS003G026082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G026082P00AtanMagnitude q11EdgeS003G026082P00AtanReduced q11EdgeS003G026082P00AtanShifted q11EdgeS003G026082P00AtanPositive
    q11EdgeS003G026082P00AtanReduced_exact q11EdgeS003G026082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P00AtanMagnitude = N3.frac (670509254695901286759) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (1 : Int) * 117398507387500000000 < (670509254695901286759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 553110747308401286758 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G026082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G026082P00AtanShifted.lo = N3.frac (25467733169265326401027411756197316583385751211107117434400932944550967838116091207883865015645031101925520066855552860498469952617) (((477313995361328125 * 2 ^ 377 : Nat) : Int)) := root158SharedFracBridge_09a35897b93739a2
  have hBridge24 : q11EdgeS003G026082P00AtanShifted.hi = N3.frac (25467733169398989390777354947851189537260416732180411877922443574237464095280788828817965887467346387028334905550140274140633785239) (((477313995361328125 * 2 ^ 377 : Nat) : Int)) := root158SharedFracBridge_a8010df73ed6d38c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 377 : Nat) : Int) - (25467733169398989390777354947851189537260416732180411877922443574237464095280788828817965887467346387028334905550140274140633785239 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 377 : Nat) : Int) : Int) = (205330463355905961806260110887536712795180606736984192694685119689035114050120506348537794708983198592150860852639386868780539944041 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 377 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082P00AtanShifted.hi) = N3.frac (205330463355905961806260110887536712795180606736984192694685119689035114050120506348537794708983198592150860852639386868780539944041) (((477313995361328125 * 2 ^ 377 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 377 : Nat) : Int) - (25467733169265326401027411756197316583385751211107117434400932944550967838116091207883865015645031101925520066855552860498469952617 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 377 : Nat) : Int) : Int) = (205330463356039624796744707555864525455654450407240651627082586016051994116840828426504314716474177330974664034266209742339880936343 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 377 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082P00AtanShifted.lo) = N3.frac (205330463356039624796744707555864525455654450407240651627082586016051994116840828426504314716474177330974664034266209742339880936343) (((477313995361328125 * 2 ^ 377 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G026082P00AtanPositive.lo = N3.frac (205330463355905961806260110887536712795180606736984192694685119689035114050120506348537794708983198592150860852639386868780539944041) (((477313995361328125 * 2 ^ 377 : Nat) : Int)) := root158SharedFracBridge_ae597a684bbf0981
  have hBridge46 : q11EdgeS003G026082P00AtanPositive.hi = N3.frac (205330463356039624796744707555864525455654450407240651627082586016051994116840828426504314716474177330974664034266209742339880936343) (((477313995361328125 * 2 ^ 377 : Nat) : Int)) := root158SharedFracBridge_8e75b4f33b4b1897
  have hInt47 : (((477313995361328125 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (205330463355905961806260110887536712795180606736984192694685119689035114050120506348537794708983198592150860852639386868780539944041 : Int) * ((477313995361328125 * 2 ^ 377 : Nat) : Int) = (205330463355905961806260110887536712795180606736984192694685119689035114050120506348537794708983198592150860852639386868780539944041 : Int) * ((477313995361328125 * 2 ^ 377 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082P00AtanShifted.hi) = q11EdgeS003G026082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 377 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (205330463356039624796744707555864525455654450407240651627082586016051994116840828426504314716474177330974664034266209742339880936343 : Int) * ((477313995361328125 * 2 ^ 377 : Nat) : Int) = (205330463356039624796744707555864525455654450407240651627082586016051994116840828426504314716474177330974664034266209742339880936343 : Int) * ((477313995361328125 * 2 ^ 377 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082P00AtanShifted.lo) = q11EdgeS003G026082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G026082P00AtanValue_exact : atanI q11EdgeS003G026082P00AtanArgument = q11EdgeS003G026082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G026082P00AtanArgument q11EdgeS003G026082P00AtanMagnitude q11EdgeS003G026082P00AtanPositive q11EdgeS003G026082P00AtanValue
    q11EdgeS003G026082P00AtanMagnitude_exact q11EdgeS003G026082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P00AtanArgument = N3.frac (670509254695901286759) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (0 : Int) * 117398507387500000000 ≤ (670509254695901286759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 670509254695901286759 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G026082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082P00AtanPositive.lo = N3.frac (205330463355905961806260110887536712795180606736984192694685119689035114050120506348537794708983198592150860852639386868780539944041) (((477313995361328125 * 2 ^ 377 : Nat) : Int)) := root158SharedFracBridge_ae597a684bbf0981
  have hBridge10 : q11EdgeS003G026082P00AtanPositive.hi = N3.frac (205330463356039624796744707555864525455654450407240651627082586016051994116840828426504314716474177330974664034266209742339880936343) (((477313995361328125 * 2 ^ 377 : Nat) : Int)) := root158SharedFracBridge_8e75b4f33b4b1897
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 377) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1536528711594 : Int) * ((477313995361328125 * 2 ^ 377 : Nat) : Int) ≤ (205330463355905961806260110887536712795180606736984192694685119689035114050120506348537794708983198592150860852639386868780539944041 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 80221725409223480076700034720085220393109561710261205028627744477296739057239913539279438534814330534246456039491189984707861282816 rfl
  have hInt13 : (205330463355905961806260110887536712795180606736984192694685119689035114050120506348537794708983198592150860852639386868780539944041 : Int) * 1099511627776 < ((1536528711594 : Int)+1) * ((477313995361328125 * 2 ^ 377 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 66708969925564461243135595116547677382081577755815556882497146929187088076492777204918230051632761449188975896508810015292138717183 rfl
  have hBridge14 : (rdn q11EdgeS003G026082P00AtanPositive.lo) = N3.frac (1536528711594) 1099511627776 := root129_rdn_cert (1536528711594 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 377) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 377 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1536528711596 : Int)-1) * ((477313995361328125 * 2 ^ 377 : Nat) : Int) < (205330463356039624796744707555864525455654450407240651627082586016051994116840828426504314716474177330974664034266209742339880936343 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 80255042315562420604804087174629391972951778382217786553980581459441725607466420261559516707934642436366817593952035360522966663167 rfl
  have hInt17 : (205330463356039624796744707555864525455654450407240651627082586016051994116840828426504314716474177330974664034266209742339880936343 : Int) * 1099511627776 ≤ (1536528711596 : Int) * ((477313995361328125 * 2 ^ 377 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 66675653019225520715031542662003505802239361083858975357144309947042101526266270482638151878512449547068614342047964639477033336832 rfl
  have hBridge18 : (rup q11EdgeS003G026082P00AtanPositive.hi) = N3.frac (1536528711596) 1099511627776 := root129_rup_cert (1536528711596 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G026082P00AtanValue.lo = N3.frac (768264355797) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G026082P00AtanValue.hi = N3.frac (384132177899) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1536528711594 : Int) * 549755813888 = (768264355797 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G026082P00AtanPositive.lo) = q11EdgeS003G026082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1536528711596 : Int) * 274877906944 = (384132177899 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G026082P00AtanPositive.hi) = q11EdgeS003G026082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G026082P00 : EV := ⟨⟨((-7686472475 : Rat) / 1099511627776), ((-7686472471 : Rat) / 1099511627776)⟩, ⟨((826804214543 : Rat) / 1099511627776), ((51675263409 : Rat) / 68719476736)⟩, ⟨((768264355797 : Rat) / 549755813888), ((384132177899 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G026082P00AtU_exact : edge q11EdgeS003G026082P00U q11EdgeS003G026082Y = q11EdgeS003G026082P00 := by
  refine q11Edge082_exact q11EdgeS003G026082P00U q11EdgeS003G026082Y q11EdgeS003G026082P00LogArgument q11EdgeS003G026082P00AtanArgument q11EdgeS003G026082P00LogValue q11EdgeS003G026082P00AtanValue q11EdgeS003G026082P00
    q11EdgeS003G026082P00LogArgument_exact q11EdgeS003G026082P00AtanArgument_exact q11EdgeS003G026082P00LogValue_exact q11EdgeS003G026082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P00U = N3.frac (670509254695901286759) (320910158181156205000) := rfl
  have hBridge5 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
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
  have hInt17 : 0 < (320910158181156205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320910158181156204999 rfl
  have hInt18 : (0 : Int) * 320910158181156205000 ≤ (670509254695901286759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 670509254695901286759 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G026082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (64182031636231241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64182031636231240 rfl
  have hInt22 : (0 : Int) * 64182031636231241 ≤ (23479701477500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23479701477500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G026082P00LogValue.lo = N3.frac (826804214543) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G026082P00LogValue.hi = N3.frac (51675263409) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (826804214543 : Int) * (1099511627776 : Int) = (826804214543 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P00LogValue.lo) = N3.frac (826804214543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (51675263409 : Int) * (68719476736 : Int) = (51675263409 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P00LogValue.hi) = N3.frac (51675263409) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G026082P00AtanValue.lo = N3.frac (768264355797) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G026082P00AtanValue.hi = N3.frac (384132177899) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((826804214543 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-272707413233 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P00LogValue.lo) - (1 : Rat)) = N3.frac (-272707413233) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (670509254695901286759 : Int) * (-272707413233 : Int) * (352844450391616702449272750080000 : Int) = (-182852844396905997959563044281847 : Int) * 320910158181156205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P00LogValue.lo) - (1 : Rat))) = N3.frac (-182852844396905997959563044281847) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1102638907473802195153977344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23479701477500000 : Int) * (768264355797 : Int) * (1102638907473802195153977344 : Int) = (563706804059918955939609375 : Int) * 64182031636231241 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G026082Y * q11EdgeS003G026082P00AtanValue.lo) = N3.frac (563706804059918955939609375) (1102638907473802195153977344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1102638907473802195153977344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-182852844396905997959563044281847 : Int) * 1102638907473802195153977344 + (563706804059918955939609375 : Int) * 352844450391616702449272750080000) * (352844450391616702449272750080000 : Int) = (-2466667097731932058888044281847 : Int) * 352844450391616702449272750080000 * 1102638907473802195153977344 := rfl
  have hBridge57 : ((q11EdgeS003G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P00AtanValue.lo)) = N3.frac (-2466667097731932058888044281847) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((51675263409 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-17044213327 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P00LogValue.hi) - (1 : Rat)) = N3.frac (-17044213327) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (22052778149476043903079546880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (670509254695901286759 : Int) * (-17044213327 : Int) * (22052778149476043903079546880000 : Int) = (-11428302774764718044054196437193 : Int) * 320910158181156205000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS003G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P00LogValue.hi) - (1 : Rat))) = N3.frac (-11428302774764718044054196437193) (22052778149476043903079546880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (551319453736901097576988672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23479701477500000 : Int) * (384132177899 : Int) * (551319453736901097576988672 : Int) = (281853402030326348305390625 : Int) * 64182031636231241 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G026082Y * q11EdgeS003G026082P00AtanValue.hi) = N3.frac (281853402030326348305390625) (551319453736901097576988672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (22052778149476043903079546880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (551319453736901097576988672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (22052778149476043903079546880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-11428302774764718044054196437193 : Int) * 551319453736901097576988672 + (281853402030326348305390625 : Int) * 22052778149476043903079546880000) * (22052778149476043903079546880000 : Int) = (-154166693551664111838571437193 : Int) * 22052778149476043903079546880000 * 551319453736901097576988672 := rfl
  have hBridge77 : ((q11EdgeS003G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P00AtanValue.hi)) = N3.frac (-154166693551664111838571437193) (22052778149476043903079546880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (352844450391616702449272750080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-7686472475 : Int) * 352844450391616702449272750080000 ≤ (-2466667097731932058888044281847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82926458365167420378710150217728 rfl
  have hInt80 : (-2466667097731932058888044281847 : Int) * 1099511627776 < ((-7686472475 : Int)+1) * 352844450391616702449272750080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269917992026449282070562599862271 rfl
  have hBridge81 : (rdn ((q11EdgeS003G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P00AtanValue.lo))) = N3.frac (-7686472475) 1099511627776 := root129_rdn_cert (-7686472475 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (22052778149476043903079546880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-7686472471 : Int)-1) * 22052778149476043903079546880000 < (-154166693551664111838571437193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1236742323255380068818309087231 rfl
  have hInt84 : (-154166693551664111838571437193 : Int) * 1099511627776 ≤ (-7686472471 : Int) * 22052778149476043903079546880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20816035826220663834261237792768 rfl
  have hBridge85 : (rup ((q11EdgeS003G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P00AtanValue.hi))) = N3.frac (-7686472471) 1099511627776 := root129_rup_cert (-7686472471 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G026082P00.g.lo = N3.frac (-7686472475) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-7686472475 : Int) * 1099511627776 = (-7686472475 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P00AtanValue.lo))) = q11EdgeS003G026082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G026082P00.g.hi = N3.frac (-7686472471) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-7686472471 : Int) * 1099511627776 = (-7686472471 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P00AtanValue.hi))) = q11EdgeS003G026082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G026082P00.l.lo = N3.frac (826804214543) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826804214543 : Int) * 1099511627776 = (826804214543 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P00LogValue.lo) = q11EdgeS003G026082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G026082P00.l.hi = N3.frac (51675263409) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (51675263409 : Int) * 68719476736 = (51675263409 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P00LogValue.hi) = q11EdgeS003G026082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G026082P00.a.lo = N3.frac (768264355797) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (768264355797 : Int) * 549755813888 = (768264355797 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G026082P00AtanValue.lo = q11EdgeS003G026082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G026082P00.a.hi = N3.frac (384132177899) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (384132177899 : Int) * 274877906944 = (384132177899 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G026082P00AtanValue.hi = q11EdgeS003G026082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G026082P00_exact : edge (q11EdgeS003G026082X - pinnedEdge 0) q11EdgeS003G026082Y = q11EdgeS003G026082P00 := by
  rw [q11EdgeS003G026082P00U_exact]
  exact q11EdgeS003G026082P00AtU_exact

end Li2Lean.P0.Q11Data
end
