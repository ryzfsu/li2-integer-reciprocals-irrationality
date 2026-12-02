/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G013.Coordinates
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
def q11EdgeS004G013082P07U : Rat := ((708418970748701235803 : Rat) / 697503159701457625625)
def q11EdgeS004G013082P07LogArgument : Rat := ((739491075485657926258669368812939409054809 : Rat) / 486510657793517101048196499297462656640625)
def q11EdgeS004G013082P07AtanArgument : Rat := ((708418970748701235803 : Rat) / 487476807006250000000)
theorem q11EdgeS004G013082P07U_exact : q11EdgeS004G013082X - pinnedEdge 7 = q11EdgeS004G013082P07U := by
  have hBridge1 : q11EdgeS004G013082X = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (697503159701457625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11944880203302728517049 : Int) * 32 - (36 : Int) * 5580025277611661005000) * (697503159701457625625 : Int) = (708418970748701235803 : Int) * 5580025277611661005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G013082X - pinnedEdge 7) = N3.frac (708418970748701235803) (697503159701457625625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G013082P07U = N3.frac (708418970748701235803) (697503159701457625625) := rfl
  have hInt9 : (697503159701457625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (697503159701457625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (708418970748701235803 : Int) * 697503159701457625625 = (708418970748701235803 : Int) * 697503159701457625625 := rfl
  have hBridge12 : (q11EdgeS004G013082X - pinnedEdge 7) = q11EdgeS004G013082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G013082P07LogArgument_exact : q11EdgeS004G013082P07U ^ 2 + q11EdgeS004G013082Y ^ 2 = q11EdgeS004G013082P07LogArgument := by
  have hBridge1 : q11EdgeS004G013082P07U = N3.frac (708418970748701235803) (697503159701457625625) := rfl
  have hInt2 : (697503159701457625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (697503159701457625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (486510657793517101048196499297462656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (708418970748701235803 : Int) * (708418970748701235803 : Int) * (486510657793517101048196499297462656640625 : Int) = (501857438116649217171130306312939409054809 : Int) * 697503159701457625625 * 697503159701457625625 := rfl
  have hBridge6 : (q11EdgeS004G013082P07U * q11EdgeS004G013082P07U) = N3.frac (501857438116649217171130306312939409054809) (486510657793517101048196499297462656640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P07U ^ 2) = (q11EdgeS004G013082P07U * q11EdgeS004G013082P07U) := pow_two q11EdgeS004G013082P07U
  have hBridge8 : (q11EdgeS004G013082P07U ^ 2) = N3.frac (501857438116649217171130306312939409054809) (486510657793517101048196499297462656640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt10 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779962891210000000 : Int) * (779962891210000000 : Int) * (1245467283951403778683383038201504401 : Int) = (608342111664662295264100000000000000 : Int) * 1116005055522332201 * 1116005055522332201 := rfl
  have hBridge14 : (q11EdgeS004G013082Y * q11EdgeS004G013082Y) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G013082Y ^ 2) = (q11EdgeS004G013082Y * q11EdgeS004G013082Y) := pow_two q11EdgeS004G013082Y
  have hBridge16 : (q11EdgeS004G013082Y ^ 2) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := hBridge15.trans hBridge14
  have hInt17 : (486510657793517101048196499297462656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (486510657793517101048196499297462656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((501857438116649217171130306312939409054809 : Int) * 1245467283951403778683383038201504401 + (608342111664662295264100000000000000 : Int) * 486510657793517101048196499297462656640625) * (486510657793517101048196499297462656640625 : Int) = (739491075485657926258669368812939409054809 : Int) * 486510657793517101048196499297462656640625 * 1245467283951403778683383038201504401 := rfl
  have hBridge21 : ((q11EdgeS004G013082P07U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = N3.frac (739491075485657926258669368812939409054809) (486510657793517101048196499297462656640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G013082P07LogArgument = N3.frac (739491075485657926258669368812939409054809) (486510657793517101048196499297462656640625) := rfl
  have hInt23 : (486510657793517101048196499297462656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (486510657793517101048196499297462656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (739491075485657926258669368812939409054809 : Int) * 486510657793517101048196499297462656640625 = (739491075485657926258669368812939409054809 : Int) * 486510657793517101048196499297462656640625 := rfl
  have hBridge26 : ((q11EdgeS004G013082P07U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = q11EdgeS004G013082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G013082P07AtanArgument_exact : q11EdgeS004G013082P07U / q11EdgeS004G013082Y = q11EdgeS004G013082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G013082P07U = N3.frac (708418970748701235803) (697503159701457625625) := rfl
  have hBridge2 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt3 : (697503159701457625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487476807006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (779962891210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (708418970748701235803 : Int) * 1116005055522332201 * (487476807006250000000 : Int) = (708418970748701235803 : Int) * 697503159701457625625 * (779962891210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G013082P07U / q11EdgeS004G013082Y) = N3.frac (708418970748701235803) (487476807006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G013082P07AtanArgument = N3.frac (708418970748701235803) (487476807006250000000) := rfl
  have hInt10 : (487476807006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (487476807006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (708418970748701235803 : Int) * 487476807006250000000 = (708418970748701235803 : Int) * 487476807006250000000 := rfl
  have hBridge13 : (q11EdgeS004G013082P07U / q11EdgeS004G013082Y) = q11EdgeS004G013082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G013082P07LogK : Int := 1
def q11EdgeS004G013082P07LogDown : Rat := ((835623046595 : Rat) / 1099511627776)
def q11EdgeS004G013082P07LogUp : Rat := ((208905761649 : Rat) / 274877906944)
def q11EdgeS004G013082P07LogY : Rat := ((-263888581181 : Rat) / 1935134674371)
theorem q11EdgeS004G013082P07LogK_exact : logRed q11EdgeS004G013082P07LogArgument = q11EdgeS004G013082P07LogK := by
  have hBridge1 : q11EdgeS004G013082P07LogArgument = N3.frac (739491075485657926258669368812939409054809) (486510657793517101048196499297462656640625) := rfl
  have hInt2 : (486510657793517101048196499297462656640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (231727478224273391577334633577727960279964 : Int) * 739491075485657926258669368812939409054809 + (-352223326142169328227239762358357798840427 : Int) * 486510657793517101048196499297462656640625 = 1 := rfl
  have hBridge4 : q11EdgeS004G013082P07LogArgument.num = (739491075485657926258669368812939409054809 : Int) ∧ q11EdgeS004G013082P07LogArgument.den = (486510657793517101048196499297462656640625 : Nat) := N3.canonical hInt2 (231727478224273391577334633577727960279964) (-352223326142169328227239762358357798840427) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 739491075485657926258669368812939409054809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (739491075485657926258669368812939409054809 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 739491075485657926258669368812939409054809 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 486510657793517101048196499297462656640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (486510657793517101048196499297462656640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 486510657793517101048196499297462656640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (486510657793517101048196499297462656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (973021315587034202096392998594925313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (739491075485657926258669368812939409054809 : Int) * 1 * (973021315587034202096392998594925313281250 : Int) = (739491075485657926258669368812939409054809 : Int) * 486510657793517101048196499297462656640625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G013082P07LogArgument / pow2z (1 : Int)) = N3.frac (739491075485657926258669368812939409054809) (973021315587034202096392998594925313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (973021315587034202096392998594925313281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 973021315587034202096392998594925313281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (739491075485657926258669368812939409054809 : Int) * 3 ≤ (4 : Int) * 973021315587034202096392998594925313281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1673612035891163029609563887940883025960573 rfl
  have hBridge42 : (q11EdgeS004G013082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (973021315587034202096392998594925313281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 973021315587034202096392998594925313281249 rfl
  have hInt45 : (2 : Int) * 973021315587034202096392998594925313281250 ≤ (739491075485657926258669368812939409054809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 272430595282905374583222109248967600601927 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G013082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G013082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G013082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 739491075485657926258669368812939409054809 : Int) - (Nat.log2 486510657793517101048196499297462656640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G013082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G013082P07LogDown_exact : rdn (q11EdgeS004G013082P07LogArgument / pow2z q11EdgeS004G013082P07LogK) = q11EdgeS004G013082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G013082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G013082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P07LogArgument = N3.frac (739491075485657926258669368812939409054809) (486510657793517101048196499297462656640625) := rfl
  have hInt10 : (486510657793517101048196499297462656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (973021315587034202096392998594925313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (739491075485657926258669368812939409054809 : Int) * 1 * (973021315587034202096392998594925313281250 : Int) = (739491075485657926258669368812939409054809 : Int) * 486510657793517101048196499297462656640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P07LogArgument / pow2z q11EdgeS004G013082P07LogK) = N3.frac (739491075485657926258669368812939409054809) (973021315587034202096392998594925313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (973021315587034202096392998594925313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (835623046595 : Int) * 973021315587034202096392998594925313281250 ≤ (739491075485657926258669368812939409054809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 348155406733277988986453910549616100931034 rfl
  have hInt18 : (739491075485657926258669368812939409054809 : Int) * 1099511627776 < ((835623046595 : Int)+1) * 973021315587034202096392998594925313281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 624865908853756213109939088045309212350215 rfl
  have hBridge19 : (rdn (q11EdgeS004G013082P07LogArgument / pow2z q11EdgeS004G013082P07LogK)) = N3.frac (835623046595) 1099511627776 := root129_rdn_cert (835623046595 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082P07LogDown = N3.frac (835623046595) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (835623046595 : Int) * 1099511627776 = (835623046595 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G013082P07LogArgument / pow2z q11EdgeS004G013082P07LogK)) = q11EdgeS004G013082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082P07LogUp_exact : rup (q11EdgeS004G013082P07LogArgument / pow2z q11EdgeS004G013082P07LogK) = q11EdgeS004G013082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G013082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G013082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P07LogArgument = N3.frac (739491075485657926258669368812939409054809) (486510657793517101048196499297462656640625) := rfl
  have hInt10 : (486510657793517101048196499297462656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (973021315587034202096392998594925313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (739491075485657926258669368812939409054809 : Int) * 1 * (973021315587034202096392998594925313281250 : Int) = (739491075485657926258669368812939409054809 : Int) * 486510657793517101048196499297462656640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P07LogArgument / pow2z q11EdgeS004G013082P07LogK) = N3.frac (739491075485657926258669368812939409054809) (973021315587034202096392998594925313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (973021315587034202096392998594925313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((835623046596 : Int)-1) * 973021315587034202096392998594925313281250 < (739491075485657926258669368812939409054809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348155406733277988986453910549616100931033 rfl
  have hInt18 : (739491075485657926258669368812939409054809 : Int) * 1099511627776 ≤ (835623046596 : Int) * 973021315587034202096392998594925313281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 624865908853756213109939088045309212350216 rfl
  have hBridge19 : (rup (q11EdgeS004G013082P07LogArgument / pow2z q11EdgeS004G013082P07LogK)) = N3.frac (835623046596) 1099511627776 := root129_rup_cert (835623046596 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082P07LogUp = N3.frac (208905761649) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (835623046596 : Int) * 274877906944 = (208905761649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G013082P07LogArgument / pow2z q11EdgeS004G013082P07LogK)) = q11EdgeS004G013082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082P07LogY_exact : logCoordinate q11EdgeS004G013082P07LogDown = q11EdgeS004G013082P07LogY := by
  have hBridge1 : q11EdgeS004G013082P07LogDown = N3.frac (835623046595) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((835623046595 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-263888581181 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G013082P07LogDown - (1 : Rat)) = N3.frac (-263888581181) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((835623046595 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1935134674371 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G013082P07LogDown + (1 : Rat)) = N3.frac (1935134674371) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-263888581181 : Int) * 1099511627776 * (1935134674371 : Int) = (-263888581181 : Int) * 1099511627776 * (1935134674371 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G013082P07LogDown - (1 : Rat)) / (q11EdgeS004G013082P07LogDown + (1 : Rat))) = N3.frac (-263888581181) (1935134674371) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G013082P07LogDown = ((q11EdgeS004G013082P07LogDown - (1 : Rat)) / (q11EdgeS004G013082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G013082P07LogDown = N3.frac (-263888581181) (1935134674371) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G013082P07LogY = N3.frac (-263888581181) (1935134674371) := rfl
  have hInt23 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-263888581181 : Int) * 1935134674371 = (-263888581181 : Int) * 1935134674371 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G013082P07LogDown = q11EdgeS004G013082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G013082P07LogH0 : Rat := ((285290075379312793917206884865356771716704048587761760786364307401190773697690620195454416183440289659022077823431369571360492 : Rat) / 283512804373186883441636280075615576189923258400054243063595984406485046394340772877939923100785630582448415402363792846217385)
def q11EdgeS004G013082P07LogH1 : Rat := ((25521868095065619524308799835591067224527542841560972244875665943162876370346642330866714915444954987 : Rat) / 75709484335967193256426247707970748269582252539764687033660974371478714884968335443934611746273821985)
def q11EdgeS004G013082P07LogH2 : Rat := ((4098002000910724568485073562931766136257794978222237073031394589779785426272 : Rat) / 20217520796249993071739973552068138552548836063772832355130833434465545242585)
def q11EdgeS004G013082P07LogH3 : Rat := ((156519373976923193199038823443006287889233977324391 : Rat) / 1079780560472309473660966805974377806132287797567837)
def q11EdgeS004G013082P07LogH4 : Rat := ((4646549215220223254766100 : Rat) / 41192208287482518246702051)
def q11EdgeS004G013082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082P07LogP1 : Rat := ((69637183277721227354761 : Rat) / 3744746207952956204245641)
def q11EdgeS004G013082P07LogP2 : Rat := ((4849337294854936941705275479960849549349367121 : Rat) / 14023124161978045112480088389277633845873867500881)
def q11EdgeS004G013082P07LogP3 : Rat := ((337694189977302107647320223181495375947555692493354378494308296213081 : Rat) / 52513041029220761225298632602774385850776197568241123000339827102507909721)
def q11EdgeS004G013082P07LogP4 : Rat := ((23516072199270997627590309857328164363463443359923380775679283647705133800418614243235828641 : Rat) / 196648011262252450016691552488235709791122733869518667619898634731113545155761910243986004535776161)
def q11EdgeS004G013082P07LogP5 : Rat := ((1637593029712759362129787512695513569081520983039457710364238789503790832981700356057571544671397091084848311509801 : Rat) / 736396894475810086861392935261339158934865606233907124840509050406454665959326682799843956105936702811554325720425435964201)
def q11EdgeS004G013082P07LogP6 : Rat := ((114037365944426207255024411193042447032714672206100972514289343441402031758584331836130499321941406139309101095333356142315028085355512561 : Rat) / 2757619478136623065404487548812772120447691073864832084243513938616211708824567790910187699457347311928346828413399028946912287381388089368686297841)
theorem q11EdgeS004G013082P07LogH6_exact : hsum (q11EdgeS004G013082P07LogY ^ 2) 6 0 = q11EdgeS004G013082P07LogH6 := by
  have hBridge1 : q11EdgeS004G013082P07LogY = N3.frac (-263888581181) (1935134674371) := rfl
  have hInt2 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263888581181 : Int) * (-263888581181 : Int) * (3744746207952956204245641 : Int) = (69637183277721227354761 : Int) * 1935134674371 * 1935134674371 := rfl
  have hBridge6 : (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) = N3.frac (69637183277721227354761) (3744746207952956204245641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P07LogY ^ 2) = (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) := pow_two q11EdgeS004G013082P07LogY
  have hBridge8 : (q11EdgeS004G013082P07LogY ^ 2) = N3.frac (69637183277721227354761) (3744746207952956204245641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G013082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G013082P07LogH5_exact : hsum (q11EdgeS004G013082P07LogY ^ 2) 5 1 = q11EdgeS004G013082P07LogH5 := by
  have hBridge1 : q11EdgeS004G013082P07LogY = N3.frac (-263888581181) (1935134674371) := rfl
  have hInt2 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263888581181 : Int) * (-263888581181 : Int) * (3744746207952956204245641 : Int) = (69637183277721227354761 : Int) * 1935134674371 * 1935134674371 := rfl
  have hBridge6 : (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) = N3.frac (69637183277721227354761) (3744746207952956204245641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P07LogY ^ 2) = (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) := pow_two q11EdgeS004G013082P07LogY
  have hBridge8 : (q11EdgeS004G013082P07LogY ^ 2) = N3.frac (69637183277721227354761) (3744746207952956204245641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69637183277721227354761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3744746207952956204245641 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G013082P07LogY ^ 2) * q11EdgeS004G013082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082P07LogY ^ 2) * q11EdgeS004G013082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082P07LogY ^ 2) * q11EdgeS004G013082P07LogH6)) = q11EdgeS004G013082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P07LogY ^ 2) 5 0 q11EdgeS004G013082P07LogH6 q11EdgeS004G013082P07LogH5 q11EdgeS004G013082P07LogH6_exact hBridge32
theorem q11EdgeS004G013082P07LogH4_exact : hsum (q11EdgeS004G013082P07LogY ^ 2) 4 2 = q11EdgeS004G013082P07LogH4 := by
  have hBridge1 : q11EdgeS004G013082P07LogY = N3.frac (-263888581181) (1935134674371) := rfl
  have hInt2 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263888581181 : Int) * (-263888581181 : Int) * (3744746207952956204245641 : Int) = (69637183277721227354761 : Int) * 1935134674371 * 1935134674371 := rfl
  have hBridge6 : (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) = N3.frac (69637183277721227354761) (3744746207952956204245641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P07LogY ^ 2) = (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) := pow_two q11EdgeS004G013082P07LogY
  have hBridge8 : (q11EdgeS004G013082P07LogY ^ 2) = N3.frac (69637183277721227354761) (3744746207952956204245641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P07LogH4 = N3.frac (4646549215220223254766100) (41192208287482518246702051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41192208287482518246702051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69637183277721227354761 : Int) * (1 : Int) * (41192208287482518246702051 : Int) = (69637183277721227354761 : Int) * 3744746207952956204245641 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G013082P07LogY ^ 2) * q11EdgeS004G013082P07LogH5) = N3.frac (69637183277721227354761) (41192208287482518246702051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41192208287482518246702051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41192208287482518246702051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41192208287482518246702051 + (69637183277721227354761 : Int) * 9) * (41192208287482518246702051 : Int) = (4646549215220223254766100 : Int) * 9 * 41192208287482518246702051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082P07LogY ^ 2) * q11EdgeS004G013082P07LogH5)) = N3.frac (4646549215220223254766100) (41192208287482518246702051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41192208287482518246702051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41192208287482518246702051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4646549215220223254766100 : Int) * 41192208287482518246702051 = (4646549215220223254766100 : Int) * 41192208287482518246702051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082P07LogY ^ 2) * q11EdgeS004G013082P07LogH5)) = q11EdgeS004G013082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P07LogY ^ 2) 4 1 q11EdgeS004G013082P07LogH5 q11EdgeS004G013082P07LogH4 q11EdgeS004G013082P07LogH5_exact hBridge32
theorem q11EdgeS004G013082P07LogH3_exact : hsum (q11EdgeS004G013082P07LogY ^ 2) 3 3 = q11EdgeS004G013082P07LogH3 := by
  have hBridge1 : q11EdgeS004G013082P07LogY = N3.frac (-263888581181) (1935134674371) := rfl
  have hInt2 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263888581181 : Int) * (-263888581181 : Int) * (3744746207952956204245641 : Int) = (69637183277721227354761 : Int) * 1935134674371 * 1935134674371 := rfl
  have hBridge6 : (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) = N3.frac (69637183277721227354761) (3744746207952956204245641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P07LogY ^ 2) = (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) := pow_two q11EdgeS004G013082P07LogY
  have hBridge8 : (q11EdgeS004G013082P07LogY ^ 2) = N3.frac (69637183277721227354761) (3744746207952956204245641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P07LogH3 = N3.frac (156519373976923193199038823443006287889233977324391) (1079780560472309473660966805974377806132287797567837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P07LogH4 = N3.frac (4646549215220223254766100) (41192208287482518246702051) := rfl
  have hInt19 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41192208287482518246702051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (154254365781758496237280972282053972304612542509691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69637183277721227354761 : Int) * (4646549215220223254766100 : Int) * (154254365781758496237280972282053972304612542509691 : Int) = (323572599309242423108264451564616512088776402100 : Int) * 3744746207952956204245641 * 41192208287482518246702051 := rfl
  have hBridge23 : ((q11EdgeS004G013082P07LogY ^ 2) * q11EdgeS004G013082P07LogH4) = N3.frac (323572599309242423108264451564616512088776402100) (154254365781758496237280972282053972304612542509691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (154254365781758496237280972282053972304612542509691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1079780560472309473660966805974377806132287797567837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 154254365781758496237280972282053972304612542509691 + (323572599309242423108264451564616512088776402100 : Int) * 7) * (1079780560472309473660966805974377806132287797567837 : Int) = (156519373976923193199038823443006287889233977324391 : Int) * 7 * 154254365781758496237280972282053972304612542509691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082P07LogY ^ 2) * q11EdgeS004G013082P07LogH4)) = N3.frac (156519373976923193199038823443006287889233977324391) (1079780560472309473660966805974377806132287797567837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1079780560472309473660966805974377806132287797567837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1079780560472309473660966805974377806132287797567837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156519373976923193199038823443006287889233977324391 : Int) * 1079780560472309473660966805974377806132287797567837 = (156519373976923193199038823443006287889233977324391 : Int) * 1079780560472309473660966805974377806132287797567837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082P07LogY ^ 2) * q11EdgeS004G013082P07LogH4)) = q11EdgeS004G013082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P07LogY ^ 2) 3 2 q11EdgeS004G013082P07LogH4 q11EdgeS004G013082P07LogH3 q11EdgeS004G013082P07LogH4_exact hBridge32
theorem q11EdgeS004G013082P07LogH2_exact : hsum (q11EdgeS004G013082P07LogY ^ 2) 2 4 = q11EdgeS004G013082P07LogH2 := by
  have hBridge1 : q11EdgeS004G013082P07LogY = N3.frac (-263888581181) (1935134674371) := rfl
  have hInt2 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263888581181 : Int) * (-263888581181 : Int) * (3744746207952956204245641 : Int) = (69637183277721227354761 : Int) * 1935134674371 * 1935134674371 := rfl
  have hBridge6 : (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) = N3.frac (69637183277721227354761) (3744746207952956204245641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P07LogY ^ 2) = (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) := pow_two q11EdgeS004G013082P07LogY
  have hBridge8 : (q11EdgeS004G013082P07LogY ^ 2) = N3.frac (69637183277721227354761) (3744746207952956204245641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P07LogH2 = N3.frac (4098002000910724568485073562931766136257794978222237073031394589779785426272) (20217520796249993071739973552068138552548836063772832355130833434465545242585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P07LogH3 = N3.frac (156519373976923193199038823443006287889233977324391) (1079780560472309473660966805974377806132287797567837) := rfl
  have hInt19 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1079780560472309473660966805974377806132287797567837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4043504159249998614347994710413627710509767212754566471026166686893109048517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69637183277721227354761 : Int) * (156519373976923193199038823443006287889233977324391 : Int) * (4043504159249998614347994710413627710509767212754566471026166686893109048517 : Int) = (10899568332145190827415770503627685149605553093534120401045580577335275551 : Int) * 3744746207952956204245641 * 1079780560472309473660966805974377806132287797567837 := rfl
  have hBridge23 : ((q11EdgeS004G013082P07LogY ^ 2) * q11EdgeS004G013082P07LogH3) = N3.frac (10899568332145190827415770503627685149605553093534120401045580577335275551) (4043504159249998614347994710413627710509767212754566471026166686893109048517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4043504159249998614347994710413627710509767212754566471026166686893109048517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20217520796249993071739973552068138552548836063772832355130833434465545242585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4043504159249998614347994710413627710509767212754566471026166686893109048517 + (10899568332145190827415770503627685149605553093534120401045580577335275551 : Int) * 5) * (20217520796249993071739973552068138552548836063772832355130833434465545242585 : Int) = (4098002000910724568485073562931766136257794978222237073031394589779785426272 : Int) * 5 * 4043504159249998614347994710413627710509767212754566471026166686893109048517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082P07LogY ^ 2) * q11EdgeS004G013082P07LogH3)) = N3.frac (4098002000910724568485073562931766136257794978222237073031394589779785426272) (20217520796249993071739973552068138552548836063772832355130833434465545242585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20217520796249993071739973552068138552548836063772832355130833434465545242585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20217520796249993071739973552068138552548836063772832355130833434465545242585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4098002000910724568485073562931766136257794978222237073031394589779785426272 : Int) * 20217520796249993071739973552068138552548836063772832355130833434465545242585 = (4098002000910724568485073562931766136257794978222237073031394589779785426272 : Int) * 20217520796249993071739973552068138552548836063772832355130833434465545242585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082P07LogY ^ 2) * q11EdgeS004G013082P07LogH3)) = q11EdgeS004G013082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P07LogY ^ 2) 2 3 q11EdgeS004G013082P07LogH3 q11EdgeS004G013082P07LogH2 q11EdgeS004G013082P07LogH3_exact hBridge32
theorem q11EdgeS004G013082P07LogH1_exact : hsum (q11EdgeS004G013082P07LogY ^ 2) 1 5 = q11EdgeS004G013082P07LogH1 := by
  have hBridge1 : q11EdgeS004G013082P07LogY = N3.frac (-263888581181) (1935134674371) := rfl
  have hInt2 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263888581181 : Int) * (-263888581181 : Int) * (3744746207952956204245641 : Int) = (69637183277721227354761 : Int) * 1935134674371 * 1935134674371 := rfl
  have hBridge6 : (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) = N3.frac (69637183277721227354761) (3744746207952956204245641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P07LogY ^ 2) = (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) := pow_two q11EdgeS004G013082P07LogY
  have hBridge8 : (q11EdgeS004G013082P07LogY ^ 2) = N3.frac (69637183277721227354761) (3744746207952956204245641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P07LogH1 = N3.frac (25521868095065619524308799835591067224527542841560972244875665943162876370346642330866714915444954987) (75709484335967193256426247707970748269582252539764687033660974371478714884968335443934611746273821985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P07LogH2 = N3.frac (4098002000910724568485073562931766136257794978222237073031394589779785426272) (20217520796249993071739973552068138552548836063772832355130833434465545242585) := rfl
  have hInt19 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20217520796249993071739973552068138552548836063772832355130833434465545242585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75709484335967193256426247707970748269582252539764687033660974371478714884968335443934611746273821985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69637183277721227354761 : Int) * (4098002000910724568485073562931766136257794978222237073031394589779785426272 : Int) * (75709484335967193256426247707970748269582252539764687033660974371478714884968335443934611746273821985 : Int) = (285373316409888438833383932934151134666791994972743233655341152669971408690530516221844333353680992 : Int) * 3744746207952956204245641 * 20217520796249993071739973552068138552548836063772832355130833434465545242585 := rfl
  have hBridge23 : ((q11EdgeS004G013082P07LogY ^ 2) * q11EdgeS004G013082P07LogH2) = N3.frac (285373316409888438833383932934151134666791994972743233655341152669971408690530516221844333353680992) (75709484335967193256426247707970748269582252539764687033660974371478714884968335443934611746273821985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75709484335967193256426247707970748269582252539764687033660974371478714884968335443934611746273821985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75709484335967193256426247707970748269582252539764687033660974371478714884968335443934611746273821985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75709484335967193256426247707970748269582252539764687033660974371478714884968335443934611746273821985 + (285373316409888438833383932934151134666791994972743233655341152669971408690530516221844333353680992 : Int) * 3) * (75709484335967193256426247707970748269582252539764687033660974371478714884968335443934611746273821985 : Int) = (25521868095065619524308799835591067224527542841560972244875665943162876370346642330866714915444954987 : Int) * 3 * 75709484335967193256426247707970748269582252539764687033660974371478714884968335443934611746273821985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082P07LogY ^ 2) * q11EdgeS004G013082P07LogH2)) = N3.frac (25521868095065619524308799835591067224527542841560972244875665943162876370346642330866714915444954987) (75709484335967193256426247707970748269582252539764687033660974371478714884968335443934611746273821985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75709484335967193256426247707970748269582252539764687033660974371478714884968335443934611746273821985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75709484335967193256426247707970748269582252539764687033660974371478714884968335443934611746273821985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25521868095065619524308799835591067224527542841560972244875665943162876370346642330866714915444954987 : Int) * 75709484335967193256426247707970748269582252539764687033660974371478714884968335443934611746273821985 = (25521868095065619524308799835591067224527542841560972244875665943162876370346642330866714915444954987 : Int) * 75709484335967193256426247707970748269582252539764687033660974371478714884968335443934611746273821985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082P07LogY ^ 2) * q11EdgeS004G013082P07LogH2)) = q11EdgeS004G013082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P07LogY ^ 2) 1 4 q11EdgeS004G013082P07LogH2 q11EdgeS004G013082P07LogH1 q11EdgeS004G013082P07LogH2_exact hBridge32
theorem q11EdgeS004G013082P07LogH0_exact : hsum (q11EdgeS004G013082P07LogY ^ 2) 0 6 = q11EdgeS004G013082P07LogH0 := by
  have hBridge1 : q11EdgeS004G013082P07LogY = N3.frac (-263888581181) (1935134674371) := rfl
  have hInt2 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263888581181 : Int) * (-263888581181 : Int) * (3744746207952956204245641 : Int) = (69637183277721227354761 : Int) * 1935134674371 * 1935134674371 := rfl
  have hBridge6 : (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) = N3.frac (69637183277721227354761) (3744746207952956204245641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P07LogY ^ 2) = (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) := pow_two q11EdgeS004G013082P07LogY
  have hBridge8 : (q11EdgeS004G013082P07LogY ^ 2) = N3.frac (69637183277721227354761) (3744746207952956204245641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P07LogH0 = N3.frac (285290075379312793917206884865356771716704048587761760786364307401190773697690620195454416183440289659022077823431369571360492) (283512804373186883441636280075615576189923258400054243063595984406485046394340772877939923100785630582448415402363792846217385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P07LogH1 = N3.frac (25521868095065619524308799835591067224527542841560972244875665943162876370346642330866714915444954987) (75709484335967193256426247707970748269582252539764687033660974371478714884968335443934611746273821985) := rfl
  have hInt19 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75709484335967193256426247707970748269582252539764687033660974371478714884968335443934611746273821985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (283512804373186883441636280075615576189923258400054243063595984406485046394340772877939923100785630582448415402363792846217385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69637183277721227354761 : Int) * (25521868095065619524308799835591067224527542841560972244875665943162876370346642330866714915444954987 : Int) * (283512804373186883441636280075615576189923258400054243063595984406485046394340772877939923100785630582448415402363792846217385 : Int) = (1777271006125910475570604789741195526780790187707517722768322994705727303349847317514493082654659076573662421067576725143107 : Int) * 3744746207952956204245641 * 75709484335967193256426247707970748269582252539764687033660974371478714884968335443934611746273821985 := rfl
  have hBridge23 : ((q11EdgeS004G013082P07LogY ^ 2) * q11EdgeS004G013082P07LogH1) = N3.frac (1777271006125910475570604789741195526780790187707517722768322994705727303349847317514493082654659076573662421067576725143107) (283512804373186883441636280075615576189923258400054243063595984406485046394340772877939923100785630582448415402363792846217385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (283512804373186883441636280075615576189923258400054243063595984406485046394340772877939923100785630582448415402363792846217385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (283512804373186883441636280075615576189923258400054243063595984406485046394340772877939923100785630582448415402363792846217385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 283512804373186883441636280075615576189923258400054243063595984406485046394340772877939923100785630582448415402363792846217385 + (1777271006125910475570604789741195526780790187707517722768322994705727303349847317514493082654659076573662421067576725143107 : Int) * 1) * (283512804373186883441636280075615576189923258400054243063595984406485046394340772877939923100785630582448415402363792846217385 : Int) = (285290075379312793917206884865356771716704048587761760786364307401190773697690620195454416183440289659022077823431369571360492 : Int) * 1 * 283512804373186883441636280075615576189923258400054243063595984406485046394340772877939923100785630582448415402363792846217385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082P07LogY ^ 2) * q11EdgeS004G013082P07LogH1)) = N3.frac (285290075379312793917206884865356771716704048587761760786364307401190773697690620195454416183440289659022077823431369571360492) (283512804373186883441636280075615576189923258400054243063595984406485046394340772877939923100785630582448415402363792846217385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (283512804373186883441636280075615576189923258400054243063595984406485046394340772877939923100785630582448415402363792846217385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (283512804373186883441636280075615576189923258400054243063595984406485046394340772877939923100785630582448415402363792846217385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (285290075379312793917206884865356771716704048587761760786364307401190773697690620195454416183440289659022077823431369571360492 : Int) * 283512804373186883441636280075615576189923258400054243063595984406485046394340772877939923100785630582448415402363792846217385 = (285290075379312793917206884865356771716704048587761760786364307401190773697690620195454416183440289659022077823431369571360492 : Int) * 283512804373186883441636280075615576189923258400054243063595984406485046394340772877939923100785630582448415402363792846217385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082P07LogY ^ 2) * q11EdgeS004G013082P07LogH1)) = q11EdgeS004G013082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P07LogY ^ 2) 0 5 q11EdgeS004G013082P07LogH1 q11EdgeS004G013082P07LogH0 q11EdgeS004G013082P07LogH1_exact hBridge32
theorem q11EdgeS004G013082P07LogP0_exact : (q11EdgeS004G013082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G013082P07LogP0 := by
  have hBridge1 : q11EdgeS004G013082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G013082P07LogP1_exact : (q11EdgeS004G013082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G013082P07LogP1 := by
  have hBridge1 : q11EdgeS004G013082P07LogP1 = N3.frac (69637183277721227354761) (3744746207952956204245641) := rfl
  have hBridge2 : q11EdgeS004G013082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082P07LogY = N3.frac (-263888581181) (1935134674371) := rfl
  have hInt4 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-263888581181 : Int) * (-263888581181 : Int) * (3744746207952956204245641 : Int) = (69637183277721227354761 : Int) * 1935134674371 * 1935134674371 := rfl
  have hBridge8 : (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) = N3.frac (69637183277721227354761) (3744746207952956204245641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P07LogY ^ 2) = (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) := pow_two q11EdgeS004G013082P07LogY
  have hBridge10 : (q11EdgeS004G013082P07LogY ^ 2) = N3.frac (69637183277721227354761) (3744746207952956204245641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (69637183277721227354761 : Int) * (3744746207952956204245641 : Int) = (69637183277721227354761 : Int) * 1 * 3744746207952956204245641 := rfl
  have hBridge15 : (q11EdgeS004G013082P07LogP0 * (q11EdgeS004G013082P07LogY ^ 2)) = N3.frac (69637183277721227354761) (3744746207952956204245641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69637183277721227354761 : Int) * 3744746207952956204245641 = (69637183277721227354761 : Int) * 3744746207952956204245641 := rfl
  have hBridge19 : (q11EdgeS004G013082P07LogP0 * (q11EdgeS004G013082P07LogY ^ 2)) = q11EdgeS004G013082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P07LogY ^ 2) 0 q11EdgeS004G013082P07LogP0 q11EdgeS004G013082P07LogP1 q11EdgeS004G013082P07LogP0_exact hBridge19
theorem q11EdgeS004G013082P07LogP2_exact : (q11EdgeS004G013082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G013082P07LogP2 := by
  have hBridge1 : q11EdgeS004G013082P07LogP2 = N3.frac (4849337294854936941705275479960849549349367121) (14023124161978045112480088389277633845873867500881) := rfl
  have hBridge2 : q11EdgeS004G013082P07LogP1 = N3.frac (69637183277721227354761) (3744746207952956204245641) := rfl
  have hBridge3 : q11EdgeS004G013082P07LogY = N3.frac (-263888581181) (1935134674371) := rfl
  have hInt4 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-263888581181 : Int) * (-263888581181 : Int) * (3744746207952956204245641 : Int) = (69637183277721227354761 : Int) * 1935134674371 * 1935134674371 := rfl
  have hBridge8 : (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) = N3.frac (69637183277721227354761) (3744746207952956204245641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P07LogY ^ 2) = (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) := pow_two q11EdgeS004G013082P07LogY
  have hBridge10 : (q11EdgeS004G013082P07LogY ^ 2) = N3.frac (69637183277721227354761) (3744746207952956204245641) := hBridge9.trans hBridge8
  have hInt11 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14023124161978045112480088389277633845873867500881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69637183277721227354761 : Int) * (69637183277721227354761 : Int) * (14023124161978045112480088389277633845873867500881 : Int) = (4849337294854936941705275479960849549349367121 : Int) * 3744746207952956204245641 * 3744746207952956204245641 := rfl
  have hBridge15 : (q11EdgeS004G013082P07LogP1 * (q11EdgeS004G013082P07LogY ^ 2)) = N3.frac (4849337294854936941705275479960849549349367121) (14023124161978045112480088389277633845873867500881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14023124161978045112480088389277633845873867500881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14023124161978045112480088389277633845873867500881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4849337294854936941705275479960849549349367121 : Int) * 14023124161978045112480088389277633845873867500881 = (4849337294854936941705275479960849549349367121 : Int) * 14023124161978045112480088389277633845873867500881 := rfl
  have hBridge19 : (q11EdgeS004G013082P07LogP1 * (q11EdgeS004G013082P07LogY ^ 2)) = q11EdgeS004G013082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P07LogY ^ 2) 1 q11EdgeS004G013082P07LogP1 q11EdgeS004G013082P07LogP2 q11EdgeS004G013082P07LogP1_exact hBridge19
theorem q11EdgeS004G013082P07LogP3_exact : (q11EdgeS004G013082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G013082P07LogP3 := by
  have hBridge1 : q11EdgeS004G013082P07LogP3 = N3.frac (337694189977302107647320223181495375947555692493354378494308296213081) (52513041029220761225298632602774385850776197568241123000339827102507909721) := rfl
  have hBridge2 : q11EdgeS004G013082P07LogP2 = N3.frac (4849337294854936941705275479960849549349367121) (14023124161978045112480088389277633845873867500881) := rfl
  have hBridge3 : q11EdgeS004G013082P07LogY = N3.frac (-263888581181) (1935134674371) := rfl
  have hInt4 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-263888581181 : Int) * (-263888581181 : Int) * (3744746207952956204245641 : Int) = (69637183277721227354761 : Int) * 1935134674371 * 1935134674371 := rfl
  have hBridge8 : (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) = N3.frac (69637183277721227354761) (3744746207952956204245641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P07LogY ^ 2) = (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) := pow_two q11EdgeS004G013082P07LogY
  have hBridge10 : (q11EdgeS004G013082P07LogY ^ 2) = N3.frac (69637183277721227354761) (3744746207952956204245641) := hBridge9.trans hBridge8
  have hInt11 : (14023124161978045112480088389277633845873867500881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52513041029220761225298632602774385850776197568241123000339827102507909721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4849337294854936941705275479960849549349367121 : Int) * (69637183277721227354761 : Int) * (52513041029220761225298632602774385850776197568241123000339827102507909721 : Int) = (337694189977302107647320223181495375947555692493354378494308296213081 : Int) * 14023124161978045112480088389277633845873867500881 * 3744746207952956204245641 := rfl
  have hBridge15 : (q11EdgeS004G013082P07LogP2 * (q11EdgeS004G013082P07LogY ^ 2)) = N3.frac (337694189977302107647320223181495375947555692493354378494308296213081) (52513041029220761225298632602774385850776197568241123000339827102507909721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52513041029220761225298632602774385850776197568241123000339827102507909721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52513041029220761225298632602774385850776197568241123000339827102507909721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (337694189977302107647320223181495375947555692493354378494308296213081 : Int) * 52513041029220761225298632602774385850776197568241123000339827102507909721 = (337694189977302107647320223181495375947555692493354378494308296213081 : Int) * 52513041029220761225298632602774385850776197568241123000339827102507909721 := rfl
  have hBridge19 : (q11EdgeS004G013082P07LogP2 * (q11EdgeS004G013082P07LogY ^ 2)) = q11EdgeS004G013082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P07LogY ^ 2) 2 q11EdgeS004G013082P07LogP2 q11EdgeS004G013082P07LogP3 q11EdgeS004G013082P07LogP2_exact hBridge19
theorem q11EdgeS004G013082P07LogP4_exact : (q11EdgeS004G013082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G013082P07LogP4 := by
  have hBridge1 : q11EdgeS004G013082P07LogP4 = N3.frac (23516072199270997627590309857328164363463443359923380775679283647705133800418614243235828641) (196648011262252450016691552488235709791122733869518667619898634731113545155761910243986004535776161) := rfl
  have hBridge2 : q11EdgeS004G013082P07LogP3 = N3.frac (337694189977302107647320223181495375947555692493354378494308296213081) (52513041029220761225298632602774385850776197568241123000339827102507909721) := rfl
  have hBridge3 : q11EdgeS004G013082P07LogY = N3.frac (-263888581181) (1935134674371) := rfl
  have hInt4 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-263888581181 : Int) * (-263888581181 : Int) * (3744746207952956204245641 : Int) = (69637183277721227354761 : Int) * 1935134674371 * 1935134674371 := rfl
  have hBridge8 : (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) = N3.frac (69637183277721227354761) (3744746207952956204245641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P07LogY ^ 2) = (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) := pow_two q11EdgeS004G013082P07LogY
  have hBridge10 : (q11EdgeS004G013082P07LogY ^ 2) = N3.frac (69637183277721227354761) (3744746207952956204245641) := hBridge9.trans hBridge8
  have hInt11 : (52513041029220761225298632602774385850776197568241123000339827102507909721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (196648011262252450016691552488235709791122733869518667619898634731113545155761910243986004535776161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (337694189977302107647320223181495375947555692493354378494308296213081 : Int) * (69637183277721227354761 : Int) * (196648011262252450016691552488235709791122733869518667619898634731113545155761910243986004535776161 : Int) = (23516072199270997627590309857328164363463443359923380775679283647705133800418614243235828641 : Int) * 52513041029220761225298632602774385850776197568241123000339827102507909721 * 3744746207952956204245641 := rfl
  have hBridge15 : (q11EdgeS004G013082P07LogP3 * (q11EdgeS004G013082P07LogY ^ 2)) = N3.frac (23516072199270997627590309857328164363463443359923380775679283647705133800418614243235828641) (196648011262252450016691552488235709791122733869518667619898634731113545155761910243986004535776161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (196648011262252450016691552488235709791122733869518667619898634731113545155761910243986004535776161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (196648011262252450016691552488235709791122733869518667619898634731113545155761910243986004535776161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23516072199270997627590309857328164363463443359923380775679283647705133800418614243235828641 : Int) * 196648011262252450016691552488235709791122733869518667619898634731113545155761910243986004535776161 = (23516072199270997627590309857328164363463443359923380775679283647705133800418614243235828641 : Int) * 196648011262252450016691552488235709791122733869518667619898634731113545155761910243986004535776161 := rfl
  have hBridge19 : (q11EdgeS004G013082P07LogP3 * (q11EdgeS004G013082P07LogY ^ 2)) = q11EdgeS004G013082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P07LogY ^ 2) 3 q11EdgeS004G013082P07LogP3 q11EdgeS004G013082P07LogP4 q11EdgeS004G013082P07LogP3_exact hBridge19
theorem q11EdgeS004G013082P07LogP5_exact : (q11EdgeS004G013082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G013082P07LogP5 := by
  have hBridge1 : q11EdgeS004G013082P07LogP5 = N3.frac (1637593029712759362129787512695513569081520983039457710364238789503790832981700356057571544671397091084848311509801) (736396894475810086861392935261339158934865606233907124840509050406454665959326682799843956105936702811554325720425435964201) := rfl
  have hBridge2 : q11EdgeS004G013082P07LogP4 = N3.frac (23516072199270997627590309857328164363463443359923380775679283647705133800418614243235828641) (196648011262252450016691552488235709791122733869518667619898634731113545155761910243986004535776161) := rfl
  have hBridge3 : q11EdgeS004G013082P07LogY = N3.frac (-263888581181) (1935134674371) := rfl
  have hInt4 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-263888581181 : Int) * (-263888581181 : Int) * (3744746207952956204245641 : Int) = (69637183277721227354761 : Int) * 1935134674371 * 1935134674371 := rfl
  have hBridge8 : (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) = N3.frac (69637183277721227354761) (3744746207952956204245641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P07LogY ^ 2) = (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) := pow_two q11EdgeS004G013082P07LogY
  have hBridge10 : (q11EdgeS004G013082P07LogY ^ 2) = N3.frac (69637183277721227354761) (3744746207952956204245641) := hBridge9.trans hBridge8
  have hInt11 : (196648011262252450016691552488235709791122733869518667619898634731113545155761910243986004535776161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (736396894475810086861392935261339158934865606233907124840509050406454665959326682799843956105936702811554325720425435964201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23516072199270997627590309857328164363463443359923380775679283647705133800418614243235828641 : Int) * (69637183277721227354761 : Int) * (736396894475810086861392935261339158934865606233907124840509050406454665959326682799843956105936702811554325720425435964201 : Int) = (1637593029712759362129787512695513569081520983039457710364238789503790832981700356057571544671397091084848311509801 : Int) * 196648011262252450016691552488235709791122733869518667619898634731113545155761910243986004535776161 * 3744746207952956204245641 := rfl
  have hBridge15 : (q11EdgeS004G013082P07LogP4 * (q11EdgeS004G013082P07LogY ^ 2)) = N3.frac (1637593029712759362129787512695513569081520983039457710364238789503790832981700356057571544671397091084848311509801) (736396894475810086861392935261339158934865606233907124840509050406454665959326682799843956105936702811554325720425435964201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (736396894475810086861392935261339158934865606233907124840509050406454665959326682799843956105936702811554325720425435964201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (736396894475810086861392935261339158934865606233907124840509050406454665959326682799843956105936702811554325720425435964201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1637593029712759362129787512695513569081520983039457710364238789503790832981700356057571544671397091084848311509801 : Int) * 736396894475810086861392935261339158934865606233907124840509050406454665959326682799843956105936702811554325720425435964201 = (1637593029712759362129787512695513569081520983039457710364238789503790832981700356057571544671397091084848311509801 : Int) * 736396894475810086861392935261339158934865606233907124840509050406454665959326682799843956105936702811554325720425435964201 := rfl
  have hBridge19 : (q11EdgeS004G013082P07LogP4 * (q11EdgeS004G013082P07LogY ^ 2)) = q11EdgeS004G013082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P07LogY ^ 2) 4 q11EdgeS004G013082P07LogP4 q11EdgeS004G013082P07LogP5 q11EdgeS004G013082P07LogP4_exact hBridge19
theorem q11EdgeS004G013082P07LogP6_exact : (q11EdgeS004G013082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G013082P07LogP6 := by
  have hBridge1 : q11EdgeS004G013082P07LogP6 = N3.frac (114037365944426207255024411193042447032714672206100972514289343441402031758584331836130499321941406139309101095333356142315028085355512561) (2757619478136623065404487548812772120447691073864832084243513938616211708824567790910187699457347311928346828413399028946912287381388089368686297841) := rfl
  have hBridge2 : q11EdgeS004G013082P07LogP5 = N3.frac (1637593029712759362129787512695513569081520983039457710364238789503790832981700356057571544671397091084848311509801) (736396894475810086861392935261339158934865606233907124840509050406454665959326682799843956105936702811554325720425435964201) := rfl
  have hBridge3 : q11EdgeS004G013082P07LogY = N3.frac (-263888581181) (1935134674371) := rfl
  have hInt4 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-263888581181 : Int) * (-263888581181 : Int) * (3744746207952956204245641 : Int) = (69637183277721227354761 : Int) * 1935134674371 * 1935134674371 := rfl
  have hBridge8 : (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) = N3.frac (69637183277721227354761) (3744746207952956204245641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P07LogY ^ 2) = (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) := pow_two q11EdgeS004G013082P07LogY
  have hBridge10 : (q11EdgeS004G013082P07LogY ^ 2) = N3.frac (69637183277721227354761) (3744746207952956204245641) := hBridge9.trans hBridge8
  have hInt11 : (736396894475810086861392935261339158934865606233907124840509050406454665959326682799843956105936702811554325720425435964201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2757619478136623065404487548812772120447691073864832084243513938616211708824567790910187699457347311928346828413399028946912287381388089368686297841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1637593029712759362129787512695513569081520983039457710364238789503790832981700356057571544671397091084848311509801 : Int) * (69637183277721227354761 : Int) * (2757619478136623065404487548812772120447691073864832084243513938616211708824567790910187699457347311928346828413399028946912287381388089368686297841 : Int) = (114037365944426207255024411193042447032714672206100972514289343441402031758584331836130499321941406139309101095333356142315028085355512561 : Int) * 736396894475810086861392935261339158934865606233907124840509050406454665959326682799843956105936702811554325720425435964201 * 3744746207952956204245641 := rfl
  have hBridge15 : (q11EdgeS004G013082P07LogP5 * (q11EdgeS004G013082P07LogY ^ 2)) = N3.frac (114037365944426207255024411193042447032714672206100972514289343441402031758584331836130499321941406139309101095333356142315028085355512561) (2757619478136623065404487548812772120447691073864832084243513938616211708824567790910187699457347311928346828413399028946912287381388089368686297841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2757619478136623065404487548812772120447691073864832084243513938616211708824567790910187699457347311928346828413399028946912287381388089368686297841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2757619478136623065404487548812772120447691073864832084243513938616211708824567790910187699457347311928346828413399028946912287381388089368686297841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114037365944426207255024411193042447032714672206100972514289343441402031758584331836130499321941406139309101095333356142315028085355512561 : Int) * 2757619478136623065404487548812772120447691073864832084243513938616211708824567790910187699457347311928346828413399028946912287381388089368686297841 = (114037365944426207255024411193042447032714672206100972514289343441402031758584331836130499321941406139309101095333356142315028085355512561 : Int) * 2757619478136623065404487548812772120447691073864832084243513938616211708824567790910187699457347311928346828413399028946912287381388089368686297841 := rfl
  have hBridge19 : (q11EdgeS004G013082P07LogP5 * (q11EdgeS004G013082P07LogY ^ 2)) = q11EdgeS004G013082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P07LogY ^ 2) 5 q11EdgeS004G013082P07LogP5 q11EdgeS004G013082P07LogP6 q11EdgeS004G013082P07LogP5_exact hBridge19
def q11EdgeS004G013082P07LogPositive : QI := ⟨((230184631355 : Rat) / 549755813888), ((460369262737 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G013082P07LogPositive_exact : logPos q11EdgeS004G013082P07LogArgument q11EdgeS004G013082P07LogK = q11EdgeS004G013082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G013082P07LogArgument q11EdgeS004G013082P07LogK q11EdgeS004G013082P07LogDown q11EdgeS004G013082P07LogUp q11EdgeS004G013082P07LogY q11EdgeS004G013082P07LogH0 q11EdgeS004G013082P07LogP6 q11EdgeS004G013082P07LogPositive
    q11EdgeS004G013082P07LogDown_exact q11EdgeS004G013082P07LogUp_exact q11EdgeS004G013082P07LogY_exact q11EdgeS004G013082P07LogH0_exact q11EdgeS004G013082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P07LogDown = N3.frac (835623046595) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G013082P07LogUp = N3.frac (208905761649) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G013082P07LogY = N3.frac (-263888581181) (1935134674371) := rfl
  have hBridge7 : q11EdgeS004G013082P07LogH0 = N3.frac (285290075379312793917206884865356771716704048587761760786364307401190773697690620195454416183440289659022077823431369571360492) (283512804373186883441636280075615576189923258400054243063595984406485046394340772877939923100785630582448415402363792846217385) := rfl
  have hBridge8 : q11EdgeS004G013082P07LogP6 = N3.frac (114037365944426207255024411193042447032714672206100972514289343441402031758584331836130499321941406139309101095333356142315028085355512561) (2757619478136623065404487548812772120447691073864832084243513938616211708824567790910187699457347311928346828413399028946912287381388089368686297841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (835623046595 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 835623046594 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G013082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1935134674371 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1935134674370 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-263888581181 : Int) * 1 < (0 : Int) * 1935134674371 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263888581180 rfl
  have hBridge16 : q11EdgeS004G013082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G013082P07LogY) = N3.frac (263888581181) (1935134674371) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-263888581181) (1935134674371))
  have hInt18 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (283512804373186883441636280075615576189923258400054243063595984406485046394340772877939923100785630582448415402363792846217385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (548635458370716024452359154627546103287662685495468258099608700728746633954993459180360741618939581851442213407558199213145378601054139835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-263888581181 : Int) * (285290075379312793917206884865356771716704048587761760786364307401190773697690620195454416183440289659022077823431369571360492 : Int) * (548635458370716024452359154627546103287662685495468258099608700728746633954993459180360741618939581851442213407558199213145378601054139835 : Int) = (-75284793216867393585612772029563820707691541059502937814359999931479970620991230779670410792208743065551002392779868753113976365758101052 : Int) * 1935134674371 * 283512804373186883441636280075615576189923258400054243063595984406485046394340772877939923100785630582448415402363792846217385 := rfl
  have hBridge22 : (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogH0) = N3.frac (-75284793216867393585612772029563820707691541059502937814359999931479970620991230779670410792208743065551002392779868753113976365758101052) (548635458370716024452359154627546103287662685495468258099608700728746633954993459180360741618939581851442213407558199213145378601054139835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (548635458370716024452359154627546103287662685495468258099608700728746633954993459180360741618939581851442213407558199213145378601054139835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (548635458370716024452359154627546103287662685495468258099608700728746633954993459180360741618939581851442213407558199213145378601054139835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-75284793216867393585612772029563820707691541059502937814359999931479970620991230779670410792208743065551002392779868753113976365758101052 : Int) * (548635458370716024452359154627546103287662685495468258099608700728746633954993459180360741618939581851442213407558199213145378601054139835 : Int) = (-150569586433734787171225544059127641415383082119005875628719999862959941241982461559340821584417486131102004785559737506227952731516202104 : Int) * 1 * 548635458370716024452359154627546103287662685495468258099608700728746633954993459180360741618939581851442213407558199213145378601054139835 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogH0)) = N3.frac (-150569586433734787171225544059127641415383082119005875628719999862959941241982461559340821584417486131102004785559737506227952731516202104) (548635458370716024452359154627546103287662685495468258099608700728746633954993459180360741618939581851442213407558199213145378601054139835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2757619478136623065404487548812772120447691073864832084243513938616211708824567790910187699457347311928346828413399028946912287381388089368686297841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5336365070863041029521080848173927744948369856962225143811165585472882527497827459227800887495883403871913603886113540454470712287681212606450605936593055333011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (263888581181 : Int) * (114037365944426207255024411193042447032714672206100972514289343441402031758584331836130499321941406139309101095333356142315028085355512561 : Int) * (5336365070863041029521080848173927744948369856962225143811165585472882527497827459227800887495883403871913603886113540454470712287681212606450605936593055333011 : Int) = (30093158700693119927681440503251906846171418339269480848820093089259609974183521645373366059228200208518361519648012372618484278178633173699313714541 : Int) * 1935134674371 * 2757619478136623065404487548812772120447691073864832084243513938616211708824567790910187699457347311928346828413399028946912287381388089368686297841 := rfl
  have hBridge32 : ((-q11EdgeS004G013082P07LogY) * q11EdgeS004G013082P07LogP6) = N3.frac (30093158700693119927681440503251906846171418339269480848820093089259609974183521645373366059228200208518361519648012372618484278178633173699313714541) (5336365070863041029521080848173927744948369856962225143811165585472882527497827459227800887495883403871913603886113540454470712287681212606450605936593055333011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1935134674371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-263888581181 : Int) * (-263888581181 : Int) * (3744746207952956204245641 : Int) = (69637183277721227354761 : Int) * 1935134674371 * 1935134674371 := rfl
  have hBridge37 : (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) = N3.frac (69637183277721227354761) (3744746207952956204245641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G013082P07LogY ^ 2) = (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogY) := pow_two q11EdgeS004G013082P07LogY
  have hBridge39 : (q11EdgeS004G013082P07LogY ^ 2) = N3.frac (69637183277721227354761) (3744746207952956204245641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3744746207952956204245641 - (69637183277721227354761 : Int) * 1) * (3744746207952956204245641 : Int) = (3675109024675234976890880 : Int) * 1 * 3744746207952956204245641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G013082P07LogY ^ 2)) = N3.frac (3675109024675234976890880) (3744746207952956204245641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5336365070863041029521080848173927744948369856962225143811165585472882527497827459227800887495883403871913603886113540454470712287681212606450605936593055333011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3744746207952956204245641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5237130193026110778859058644903671901171309893504924710340192253345418127478875550360067532069427700067606631426079067399668982507655720361992289907257093652480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3675109024675234976890880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (30093158700693119927681440503251906846171418339269480848820093089259609974183521645373366059228200208518361519648012372618484278178633173699313714541 : Int) * 3744746207952956204245641 * (5237130193026110778859058644903671901171309893504924710340192253345418127478875550360067532069427700067606631426079067399668982507655720361992289907257093652480 : Int) = (30093158700693119927681440503251906846171418339269480848820093089259609974183521645373366059228200208518361519648012372618484278178633173699313714541 : Int) * 5336365070863041029521080848173927744948369856962225143811165585472882527497827459227800887495883403871913603886113540454470712287681212606450605936593055333011 * (3675109024675234976890880 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G013082P07LogY) * q11EdgeS004G013082P07LogP6) / ((1 : Rat) - (q11EdgeS004G013082P07LogY ^ 2))) = N3.frac (30093158700693119927681440503251906846171418339269480848820093089259609974183521645373366059228200208518361519648012372618484278178633173699313714541) (5237130193026110778859058644903671901171309893504924710340192253345418127478875550360067532069427700067606631426079067399668982507655720361992289907257093652480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5237130193026110778859058644903671901171309893504924710340192253345418127478875550360067532069427700067606631426079067399668982507655720361992289907257093652480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2618565096513055389429529322451835950585654946752462355170096126672709063739437775180033766034713850033803315713039533699834491253827860180996144953628546826240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (30093158700693119927681440503251906846171418339269480848820093089259609974183521645373366059228200208518361519648012372618484278178633173699313714541 : Int) * (2618565096513055389429529322451835950585654946752462355170096126672709063739437775180033766034713850033803315713039533699834491253827860180996144953628546826240 : Int) = (30093158700693119927681440503251906846171418339269480848820093089259609974183521645373366059228200208518361519648012372618484278178633173699313714541 : Int) * 1 * 5237130193026110778859058644903671901171309893504924710340192253345418127478875550360067532069427700067606631426079067399668982507655720361992289907257093652480 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G013082P07LogY) * q11EdgeS004G013082P07LogP6) / ((1 : Rat) - (q11EdgeS004G013082P07LogY ^ 2)))) = N3.frac (30093158700693119927681440503251906846171418339269480848820093089259609974183521645373366059228200208518361519648012372618484278178633173699313714541) (2618565096513055389429529322451835950585654946752462355170096126672709063739437775180033766034713850033803315713039533699834491253827860180996144953628546826240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G013082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G013082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G013082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G013082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((208905761649 : Int) * 1099511627776 - (835623046595 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G013082P07LogUp - q11EdgeS004G013082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (835623046595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (835623046595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (835623046595 : Int) = (1 : Int) * 1099511627776 * (835623046595 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G013082P07LogUp - q11EdgeS004G013082P07LogDown) / q11EdgeS004G013082P07LogDown) = N3.frac (1) (835623046595) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (548635458370716024452359154627546103287662685495468258099608700728746633954993459180360741618939581851442213407558199213145378601054139835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2618565096513055389429529322451835950585654946752462355170096126672709063739437775180033766034713850033803315713039533699834491253827860180996144953628546826240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (201629512431505264986073757828791368195095430899939601348097401753798597907936708688862599984672966452602855309904044094887255826544745233936703161429398105620480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-150569586433734787171225544059127641415383082119005875628719999862959941241982461559340821584417486131102004785559737506227952731516202104 : Int) * 2618565096513055389429529322451835950585654946752462355170096126672709063739437775180033766034713850033803315713039533699834491253827860180996144953628546826240 - (30093158700693119927681440503251906846171418339269480848820093089259609974183521645373366059228200208518361519648012372618484278178633173699313714541 : Int) * 548635458370716024452359154627546103287662685495468258099608700728746633954993459180360741618939581851442213407558199213145378601054139835) * (201629512431505264986073757828791368195095430899939601348097401753798597907936708688862599984672966452602855309904044094887255826544745233936703161429398105620480 : Int) = (-55335964596740827777127640022333752904946787400749196222293748709143200358594924449799306664050393052177351336730175966974404333650046691155856974050721519460809 : Int) * 548635458370716024452359154627546103287662685495468258099608700728746633954993459180360741618939581851442213407558199213145378601054139835 * 2618565096513055389429529322451835950585654946752462355170096126672709063739437775180033766034713850033803315713039533699834491253827860180996144953628546826240 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P07LogY) * q11EdgeS004G013082P07LogP6) / ((1 : Rat) - (q11EdgeS004G013082P07LogY ^ 2))))) = N3.frac (-55335964596740827777127640022333752904946787400749196222293748709143200358594924449799306664050393052177351336730175966974404333650046691155856974050721519460809) (201629512431505264986073757828791368195095430899939601348097401753798597907936708688862599984672966452602855309904044094887255826544745233936703161429398105620480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G013082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (201629512431505264986073757828791368195095430899939601348097401753798597907936708688862599984672966452602855309904044094887255826544745233936703161429398105620480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (19228888743544126986129165442351471728810828294748268256005993056659564772409125203024158476321503300915036707868961724747396071104502223390264812605800448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-55335964596740827777127640022333752904946787400749196222293748709143200358594924449799306664050393052177351336730175966974404333650046691155856974050721519460809 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 201629512431505264986073757828791368195095430899939601348097401753798597907936708688862599984672966452602855309904044094887255826544745233936703161429398105620480) * (19228888743544126986129165442351471728810828294748268256005993056659564772409125203024158476321503300915036707868961724747396071104502223390264812605800448000000000000000000000 : Int) = (8051201196940754845541018305815463379979306138379124116856936123399866296627981105520981898272655276956150545037823195411133847784926298436207062988593468405421760988057453191 : Int) * 201629512431505264986073757828791368195095430899939601348097401753798597907936708688862599984672966452602855309904044094887255826544745233936703161429398105620480 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P07LogY) * q11EdgeS004G013082P07LogP6) / ((1 : Rat) - (q11EdgeS004G013082P07LogY ^ 2))))) + ((q11EdgeS004G013082P07LogK : Rat) * L2.lo)) = N3.frac (8051201196940754845541018305815463379979306138379124116856936123399866296627981105520981898272655276956150545037823195411133847784926298436207062988593468405421760988057453191) (19228888743544126986129165442351471728810828294748268256005993056659564772409125203024158476321503300915036707868961724747396071104502223390264812605800448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (548635458370716024452359154627546103287662685495468258099608700728746633954993459180360741618939581851442213407558199213145378601054139835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2618565096513055389429529322451835950585654946752462355170096126672709063739437775180033766034713850033803315713039533699834491253827860180996144953628546826240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13441967495433684332404917188586091213006362059995973423206493450253239860529113912590839998978197763506857020660269606325817055102983015595780210761959873708032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-150569586433734787171225544059127641415383082119005875628719999862959941241982461559340821584417486131102004785559737506227952731516202104 : Int) * 2618565096513055389429529322451835950585654946752462355170096126672709063739437775180033766034713850033803315713039533699834491253827860180996144953628546826240 + (30093158700693119927681440503251906846171418339269480848820093089259609974183521645373366059228200208518361519648012372618484278178633173699313714541 : Int) * 548635458370716024452359154627546103287662685495468258099608700728746633954993459180360741618939581851442213407558199213145378601054139835) * (13441967495433684332404917188586091213006362059995973423206493450253239860529113912590839998978197763506857020660269606325817055102983015595780210761959873708032 : Int) = (-3689064306140432089148059970231387404496399583095919853203083243894993734856596300918336288710859645270413900307889886196574028551120007487756497686735147161433 : Int) * 548635458370716024452359154627546103287662685495468258099608700728746633954993459180360741618939581851442213407558199213145378601054139835 * 2618565096513055389429529322451835950585654946752462355170096126672709063739437775180033766034713850033803315713039533699834491253827860180996144953628546826240 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P07LogY) * q11EdgeS004G013082P07LogP6) / ((1 : Rat) - (q11EdgeS004G013082P07LogY ^ 2))))) = N3.frac (-3689064306140432089148059970231387404496399583095919853203083243894993734856596300918336288710859645270413900307889886196574028551120007487756497686735147161433) (13441967495433684332404917188586091213006362059995973423206493450253239860529113912590839998978197763506857020660269606325817055102983015595780210761959873708032) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13441967495433684332404917188586091213006362059995973423206493450253239860529113912590839998978197763506857020660269606325817055102983015595780210761959873708032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (835623046595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (67209837477168421662024585942930456065031810299979867116032467251266199302645569562954199994890988817534285103301348031629085275514915077978901053809799368540160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3689064306140432089148059970231387404496399583095919853203083243894993734856596300918336288710859645270413900307889886196574028551120007487756497686735147161433 : Int) * 835623046595 + (1 : Int) * 13441967495433684332404917188586091213006362059995973423206493450253239860529113912590839998978197763506857020660269606325817055102983015595780210761959873708032) * (67209837477168421662024585942930456065031810299979867116032467251266199302645569562954199994890988817534285103301348031629085275514915077978901053809799368540160 : Int) = (-18445321530621729636955124136370768911406276782275025422747744506203709999764725951400196684750720699713625926985785962199277517779826603091772243767077819266237 : Int) * 13441967495433684332404917188586091213006362059995973423206493450253239860529113912590839998978197763506857020660269606325817055102983015595780210761959873708032 * 835623046595 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P07LogY) * q11EdgeS004G013082P07LogP6) / ((1 : Rat) - (q11EdgeS004G013082P07LogY ^ 2))))) + ((q11EdgeS004G013082P07LogUp - q11EdgeS004G013082P07LogDown) / q11EdgeS004G013082P07LogDown)) = N3.frac (-18445321530621729636955124136370768911406276782275025422747744506203709999764725951400196684750720699713625926985785962199277517779826603091772243767077819266237) (67209837477168421662024585942930456065031810299979867116032467251266199302645569562954199994890988817534285103301348031629085275514915077978901053809799368540160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G013082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (67209837477168421662024585942930456065031810299979867116032467251266199302645569562954199994890988817534285103301348031629085275514915077978901053809799368540160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6409629581181375662043055147450490576270276098249422752001997685553188257469708401008052825440501100305012235956320574915798690368167407796754937535266816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-18445321530621729636955124136370768911406276782275025422747744506203709999764725951400196684750720699713625926985785962199277517779826603091772243767077819266237 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 67209837477168421662024585942930456065031810299979867116032467251266199302645569562954199994890988817534285103301348031629085275514915077978901053809799368540160) * (6409629581181375662043055147450490576270276098249422752001997685553188257469708401008052825440501100305012235956320574915798690368167407796754937535266816000000000000000000000 : Int) = (2683733732468577333947629459255234550697512307018381621736507325068581644032117943902975920274659648215645513372208150111625210169783900867012979869184705548695563877727594963 : Int) * 67209837477168421662024585942930456065031810299979867116032467251266199302645569562954199994890988817534285103301348031629085275514915077978901053809799368540160 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P07LogY) * q11EdgeS004G013082P07LogP6) / ((1 : Rat) - (q11EdgeS004G013082P07LogY ^ 2))))) + ((q11EdgeS004G013082P07LogUp - q11EdgeS004G013082P07LogDown) / q11EdgeS004G013082P07LogDown)) + ((q11EdgeS004G013082P07LogK : Rat) * L2.hi)) = N3.frac (2683733732468577333947629459255234550697512307018381621736507325068581644032117943902975920274659648215645513372208150111625210169783900867012979869184705548695563877727594963) (6409629581181375662043055147450490576270276098249422752001997685553188257469708401008052825440501100305012235956320574915798690368167407796754937535266816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19228888743544126986129165442351471728810828294748268256005993056659564772409125203024158476321503300915036707868961724747396071104502223390264812605800448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (460369262710 : Int) * 19228888743544126986129165442351471728810828294748268256005993056659564772409125203024158476321503300915036707868961724747396071104502223390264812605800448000000000000000000000 ≤ (8051201196940754845541018305815463379979306138379124116856936123399866296627981105520981898272655276956150545037823195411133847784926298436207062988593468405421760988057453191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2380898700066201280815859516715614286592641875731725119699105402714445047635927429270178674686470795227016559016820285084102406052462750987901652019213447791464454245335433216 rfl
  have hInt115 : (8051201196940754845541018305815463379979306138379124116856936123399866296627981105520981898272655276956150545037823195411133847784926298436207062988593468405421760988057453191 : Int) * 1099511627776 < ((460369262710 : Int)+1) * 19228888743544126986129165442351471728810828294748268256005993056659564772409125203024158476321503300915036707868961724747396071104502223390264812605800448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16847990043477925705313305925635857442218186419016543136306887653945119724773197773753979801635032505688020148852141439663293665052039472402363160586587000208535545754664566783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P07LogY) * q11EdgeS004G013082P07LogP6) / ((1 : Rat) - (q11EdgeS004G013082P07LogY ^ 2))))) + ((q11EdgeS004G013082P07LogK : Rat) * L2.lo))) = N3.frac (460369262710) 1099511627776 := root129_rdn_cert (460369262710 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6409629581181375662043055147450490576270276098249422752001997685553188257469708401008052825440501100305012235956320574915798690368167407796754937535266816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((460369262737 : Int)-1) * 6409629581181375662043055147450490576270276098249422752001997685553188257469708401008052825440501100305012235956320574915798690368167407796754937535266816000000000000000000000 < (2683733732468577333947629459255234550697512307018381621736507325068581644032117943902975920274659648215645513372208150111625210169783900867012979869184705548695563877727594963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4559193790681212961441492827034968861324393491926030253804137859765995100596590264737434832152664485797585115472892571229632241632130472509078058883350096670454569681748492287 rfl
  have hInt119 : (2683733732468577333947629459255234550697512307018381621736507325068581644032117943902975920274659648215645513372208150111625210169783900867012979869184705548695563877727594963 : Int) * 1099511627776 ≤ (460369262737 : Int) * 6409629581181375662043055147450490576270276098249422752001997685553188257469708401008052825440501100305012235956320574915798690368167407796754937535266816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1850435790500162700601562320415521714945882606323392498197859825787193156873118136270617993287836614507427120483428003686166448736036935287676878651916719329545430318251507712 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P07LogY) * q11EdgeS004G013082P07LogP6) / ((1 : Rat) - (q11EdgeS004G013082P07LogY ^ 2))))) + ((q11EdgeS004G013082P07LogUp - q11EdgeS004G013082P07LogDown) / q11EdgeS004G013082P07LogDown)) + ((q11EdgeS004G013082P07LogK : Rat) * L2.hi))) = N3.frac (460369262737) 1099511627776 := root129_rup_cert (460369262737 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G013082P07LogPositive.lo = N3.frac (230184631355) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G013082P07LogPositive.hi = N3.frac (460369262737) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (460369262710 : Int) * 549755813888 = (230184631355 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P07LogY) * q11EdgeS004G013082P07LogP6) / ((1 : Rat) - (q11EdgeS004G013082P07LogY ^ 2))))) + ((q11EdgeS004G013082P07LogK : Rat) * L2.lo))) = q11EdgeS004G013082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (460369262737 : Int) * 1099511627776 = (460369262737 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G013082P07LogY * q11EdgeS004G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P07LogY) * q11EdgeS004G013082P07LogP6) / ((1 : Rat) - (q11EdgeS004G013082P07LogY ^ 2))))) + ((q11EdgeS004G013082P07LogUp - q11EdgeS004G013082P07LogDown) / q11EdgeS004G013082P07LogDown)) + ((q11EdgeS004G013082P07LogK : Rat) * L2.hi))) = q11EdgeS004G013082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G013082P07LogValue : QI := ⟨((230184631355 : Rat) / 549755813888), ((460369262737 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G013082P07LogValue_exact : logI q11EdgeS004G013082P07LogArgument = q11EdgeS004G013082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G013082P07LogArgument q11EdgeS004G013082P07LogK q11EdgeS004G013082P07LogPositive q11EdgeS004G013082P07LogValue q11EdgeS004G013082P07LogK_exact q11EdgeS004G013082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P07LogArgument = N3.frac (739491075485657926258669368812939409054809) (486510657793517101048196499297462656640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (486510657793517101048196499297462656640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486510657793517101048196499297462656640624 rfl
  have hInt7 : (0 : Int) * 486510657793517101048196499297462656640625 < (739491075485657926258669368812939409054809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 739491075485657926258669368812939409054808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G013082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082P07LogPositive.lo = N3.frac (230184631355) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G013082P07LogPositive.hi = N3.frac (460369262737) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G013082P07LogValue.lo = N3.frac (230184631355) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G013082P07LogValue.hi = N3.frac (460369262737) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (230184631355 : Int) * 549755813888 = (230184631355 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G013082P07LogPositive.lo = q11EdgeS004G013082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (460369262737 : Int) * 1099511627776 = (460369262737 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G013082P07LogPositive.hi = q11EdgeS004G013082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G013082P07AtanMagnitude : Rat := ((708418970748701235803 : Rat) / 487476807006250000000)
def q11EdgeS004G013082P07AtanReduced : Rat := ((487476807006250000000 : Rat) / 708418970748701235803)
def q11EdgeS004G013082P07AtanRatio : Rat := ((-175349684221103707409 : Rat) / 4296106304013554943212)
def q11EdgeS004G013082P07AtanDown : Rat := ((-22438808899 : Rat) / 549755813888)
def q11EdgeS004G013082P07AtanUp : Rat := ((-44877617797 : Rat) / 1099511627776)
def q11EdgeS004G013082P07AtanIndex : Nat := 3
theorem q11EdgeS004G013082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G013082P07AtanArgument = q11EdgeS004G013082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G013082P07AtanArgument = N3.frac (708418970748701235803) (487476807006250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (487476807006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487476807006249999999 rfl
  have hInt5 : (0 : Int) * 487476807006250000000 ≤ (708418970748701235803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 708418970748701235803 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G013082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G013082P07AtanMagnitude = N3.frac (708418970748701235803) (487476807006250000000) := rfl
  have hInt8 : (487476807006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (487476807006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (708418970748701235803 : Int) * 487476807006250000000 = (708418970748701235803 : Int) * 487476807006250000000 := rfl
  have hBridge11 : q11EdgeS004G013082P07AtanArgument = q11EdgeS004G013082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G013082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G013082P07AtanMagnitude = q11EdgeS004G013082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G013082P07AtanMagnitude = N3.frac (708418970748701235803) (487476807006250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (487476807006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487476807006249999999 rfl
  have hInt5 : (1 : Int) * 487476807006250000000 < (708418970748701235803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220942163742451235802 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G013082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (487476807006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (708418970748701235803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (708418970748701235803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 487476807006250000000 * (708418970748701235803 : Int) = (487476807006250000000 : Int) * 1 * (708418970748701235803 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G013082P07AtanMagnitude) = N3.frac (487476807006250000000) (708418970748701235803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G013082P07AtanReduced = N3.frac (487476807006250000000) (708418970748701235803) := rfl
  have hInt14 : (708418970748701235803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (708418970748701235803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (487476807006250000000 : Int) * 708418970748701235803 = (487476807006250000000 : Int) * 708418970748701235803 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G013082P07AtanMagnitude) = q11EdgeS004G013082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G013082P07AtanIndex_exact : atIdx q11EdgeS004G013082P07AtanReduced = q11EdgeS004G013082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G013082P07AtanReduced = N3.frac (487476807006250000000) (708418970748701235803) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (708418970748701235803 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 708418970748701235802 rfl
  have hInt12 : (1 : Int) * 708418970748701235803 ≤ (487476807006250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3191395485301298764197 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (708418970748701235803 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 708418970748701235802 rfl
  have hInt24 : (3 : Int) * 708418970748701235803 ≤ (487476807006250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1774557543803896292591 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (708418970748701235803 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 708418970748701235802 rfl
  have hInt36 : (5 : Int) * 708418970748701235803 ≤ (487476807006250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357719602306493820985 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G013082P07AtanIndex]
theorem q11EdgeS004G013082P07AtanRatio_exact : (q11EdgeS004G013082P07AtanReduced - (q11EdgeS004G013082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G013082P07AtanReduced * ((q11EdgeS004G013082P07AtanIndex : Rat) / 4)) = q11EdgeS004G013082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G013082P07AtanReduced = N3.frac (487476807006250000000) (708418970748701235803) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G013082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G013082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G013082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G013082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (708418970748701235803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2833675882994804943212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((487476807006250000000 : Int) * 4 - (3 : Int) * 708418970748701235803) * (2833675882994804943212 : Int) = (-175349684221103707409 : Int) * 708418970748701235803 * 4 := rfl
  have hBridge16 : (q11EdgeS004G013082P07AtanReduced - ((q11EdgeS004G013082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-175349684221103707409) (2833675882994804943212) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (708418970748701235803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (708418970748701235803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (487476807006250000000 : Int) * (3 : Int) * (708418970748701235803 : Int) = (365607605254687500000 : Int) * 708418970748701235803 * 4 := rfl
  have hBridge22 : (q11EdgeS004G013082P07AtanReduced * ((q11EdgeS004G013082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (365607605254687500000) (708418970748701235803) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (708418970748701235803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (708418970748701235803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 708418970748701235803 + (365607605254687500000 : Int) * 1) * (708418970748701235803 : Int) = (1074026576003388735803 : Int) * 1 * 708418970748701235803 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G013082P07AtanReduced * ((q11EdgeS004G013082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1074026576003388735803) (708418970748701235803) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2833675882994804943212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (708418970748701235803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4296106304013554943212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1074026576003388735803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-175349684221103707409 : Int) * 708418970748701235803 * (4296106304013554943212 : Int) = (-175349684221103707409 : Int) * 2833675882994804943212 * (1074026576003388735803 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082P07AtanReduced - ((q11EdgeS004G013082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082P07AtanReduced * ((q11EdgeS004G013082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-175349684221103707409) (4296106304013554943212) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G013082P07AtanRatio = N3.frac (-175349684221103707409) (4296106304013554943212) := rfl
  have hInt35 : (4296106304013554943212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4296106304013554943212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-175349684221103707409 : Int) * 4296106304013554943212 = (-175349684221103707409 : Int) * 4296106304013554943212 := rfl
  have hBridge38 : ((q11EdgeS004G013082P07AtanReduced - ((q11EdgeS004G013082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082P07AtanReduced * ((q11EdgeS004G013082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G013082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G013082P07AtanDown_exact : rdn q11EdgeS004G013082P07AtanRatio = q11EdgeS004G013082P07AtanDown := by
  have hBridge1 : q11EdgeS004G013082P07AtanRatio = N3.frac (-175349684221103707409) (4296106304013554943212) := rfl
  have hInt2 : 0 < (4296106304013554943212 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-44877617798 : Int) * 4296106304013554943212 ≤ (-175349684221103707409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3145392128163709094792 rfl
  have hInt4 : (-175349684221103707409 : Int) * 1099511627776 < ((-44877617798 : Int)+1) * 4296106304013554943212 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1150714175849845848419 rfl
  have hBridge5 : (rdn q11EdgeS004G013082P07AtanRatio) = N3.frac (-44877617798) 1099511627776 := root129_rdn_cert (-44877617798 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082P07AtanDown = N3.frac (-22438808899) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-44877617798 : Int) * 549755813888 = (-22438808899 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G013082P07AtanRatio) = q11EdgeS004G013082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G013082P07AtanUp_exact : rup q11EdgeS004G013082P07AtanRatio = q11EdgeS004G013082P07AtanUp := by
  have hBridge1 : q11EdgeS004G013082P07AtanRatio = N3.frac (-175349684221103707409) (4296106304013554943212) := rfl
  have hInt2 : 0 < (4296106304013554943212 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-44877617797 : Int)-1) * 4296106304013554943212 < (-175349684221103707409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3145392128163709094791 rfl
  have hInt4 : (-175349684221103707409 : Int) * 1099511627776 ≤ (-44877617797 : Int) * 4296106304013554943212 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1150714175849845848420 rfl
  have hBridge5 : (rup q11EdgeS004G013082P07AtanRatio) = N3.frac (-44877617797) 1099511627776 := root129_rup_cert (-44877617797 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082P07AtanUp = N3.frac (-44877617797) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-44877617797 : Int) * 1099511627776 = (-44877617797 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G013082P07AtanRatio) = q11EdgeS004G013082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G013082P07AtanH0 : Rat := ((8732941521276583344980701784375423107620940077410309810643658950390332700735691578643668918735175969197227044206383616397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G013082P07AtanH1 : Rat := ((9627351423554399091616758968987410408126598716720654803017929439542112687099765531338017610171163 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G013082P07AtanH2 : Rat := ((19108904468348462253696279307002517787457792034094980419182672568384872317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G013082P07AtanH3 : Rat := ((9031339986505115319567711311970929511130854579439 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G013082P07AtanH4 : Rat := ((3320014502636977656112175 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G013082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082P07AtanP1 : Rat := ((503500144805841592201 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G013082P07AtanP2 : Rat := ((253512395819503452078166225609042784024401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G013082P07AtanP3 : Rat := ((127643528005195818819732591881974903011580421035497068275296601 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G013082P07AtanP4 : Rat := ((64268534834144591365793202092548827109939958574127919416792580884643161945363408801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G013082P07AtanP5 : Rat := ((32359216595451076308670542893882746958447584770036531591662684761425036144750719195413109261762696361001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G013082P07AtanP6 : Rat := ((16292870241613209290025924622006359839847459940164592239951868031565206009152282911583958917456804935039110407519954522153201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G013082P07AtanH6_exact : hsum (-q11EdgeS004G013082P07AtanDown ^ 2) 6 0 = q11EdgeS004G013082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G013082P07AtanDown = N3.frac (-22438808899) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22438808899 : Int) * (-22438808899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (503500144805841592201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P07AtanDown ^ 2) = (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) := pow_two q11EdgeS004G013082P07AtanDown
  have hBridge8 : (q11EdgeS004G013082P07AtanDown ^ 2) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P07AtanDown ^ 2)) = N3.frac (-503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G013082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G013082P07AtanH5_exact : hsum (-q11EdgeS004G013082P07AtanDown ^ 2) 5 1 = q11EdgeS004G013082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G013082P07AtanDown = N3.frac (-22438808899) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22438808899 : Int) * (-22438808899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (503500144805841592201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P07AtanDown ^ 2) = (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) := pow_two q11EdgeS004G013082P07AtanDown
  have hBridge8 : (q11EdgeS004G013082P07AtanDown ^ 2) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P07AtanDown ^ 2)) = N3.frac (-503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-503500144805841592201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P07AtanDown ^ 2)) * q11EdgeS004G013082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082P07AtanDown ^ 2)) * q11EdgeS004G013082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082P07AtanDown ^ 2)) * q11EdgeS004G013082P07AtanH6)) = q11EdgeS004G013082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P07AtanDown ^ 2) 5 0 q11EdgeS004G013082P07AtanH6 q11EdgeS004G013082P07AtanH5 q11EdgeS004G013082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e9292fe283c11809 : q11EdgeS004G013082P07AtanH4 = N3.frac (3320014502636977656112175) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G013082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P07AtanH4_exact : hsum (-q11EdgeS004G013082P07AtanDown ^ 2) 4 2 = q11EdgeS004G013082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G013082P07AtanDown = N3.frac (-22438808899) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22438808899 : Int) * (-22438808899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (503500144805841592201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P07AtanDown ^ 2) = (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) := pow_two q11EdgeS004G013082P07AtanDown
  have hBridge8 : (q11EdgeS004G013082P07AtanDown ^ 2) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P07AtanDown ^ 2)) = N3.frac (-503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P07AtanH4 = N3.frac (3320014502636977656112175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e9292fe283c11809
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-503500144805841592201 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-503500144805841592201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P07AtanDown ^ 2)) * q11EdgeS004G013082P07AtanH5) = N3.frac (-503500144805841592201) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-503500144805841592201 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320014502636977656112175 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082P07AtanDown ^ 2)) * q11EdgeS004G013082P07AtanH5)) = N3.frac (3320014502636977656112175) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320014502636977656112175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320014502636977656112175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082P07AtanDown ^ 2)) * q11EdgeS004G013082P07AtanH5)) = q11EdgeS004G013082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P07AtanDown ^ 2) 4 1 q11EdgeS004G013082P07AtanH5 q11EdgeS004G013082P07AtanH4 q11EdgeS004G013082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5f224712ae96911e : q11EdgeS004G013082P07AtanH3 = N3.frac (9031339986505115319567711311970929511130854579439) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G013082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P07AtanH3_exact : hsum (-q11EdgeS004G013082P07AtanDown ^ 2) 3 3 = q11EdgeS004G013082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G013082P07AtanDown = N3.frac (-22438808899) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22438808899 : Int) * (-22438808899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (503500144805841592201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P07AtanDown ^ 2) = (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) := pow_two q11EdgeS004G013082P07AtanDown
  have hBridge8 : (q11EdgeS004G013082P07AtanDown ^ 2) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P07AtanDown ^ 2)) = N3.frac (-503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P07AtanH3 = N3.frac (9031339986505115319567711311970929511130854579439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5f224712ae96911e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P07AtanH4 = N3.frac (3320014502636977656112175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e9292fe283c11809
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-503500144805841592201 : Int) * (3320014502636977656112175 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1671627782835212402512655780153096141461147175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P07AtanDown ^ 2)) * q11EdgeS004G013082P07AtanH4) = N3.frac (-1671627782835212402512655780153096141461147175) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1671627782835212402512655780153096141461147175 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9031339986505115319567711311970929511130854579439 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082P07AtanDown ^ 2)) * q11EdgeS004G013082P07AtanH4)) = N3.frac (9031339986505115319567711311970929511130854579439) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9031339986505115319567711311970929511130854579439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9031339986505115319567711311970929511130854579439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082P07AtanDown ^ 2)) * q11EdgeS004G013082P07AtanH4)) = q11EdgeS004G013082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P07AtanDown ^ 2) 3 2 q11EdgeS004G013082P07AtanH4 q11EdgeS004G013082P07AtanH3 q11EdgeS004G013082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b4d9ec784c9c03d1 : q11EdgeS004G013082P07AtanH2 = N3.frac (19108904468348462253696279307002517787457792034094980419182672568384872317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G013082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P07AtanH2_exact : hsum (-q11EdgeS004G013082P07AtanDown ^ 2) 2 4 = q11EdgeS004G013082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G013082P07AtanDown = N3.frac (-22438808899) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22438808899 : Int) * (-22438808899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (503500144805841592201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P07AtanDown ^ 2) = (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) := pow_two q11EdgeS004G013082P07AtanDown
  have hBridge8 : (q11EdgeS004G013082P07AtanDown ^ 2) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P07AtanDown ^ 2)) = N3.frac (-503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P07AtanH2 = N3.frac (19108904468348462253696279307002517787457792034094980419182672568384872317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b4d9ec784c9c03d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P07AtanH3 = N3.frac (9031339986505115319567711311970929511130854579439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5f224712ae96911e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-503500144805841592201 : Int) * (9031339986505115319567711311970929511130854579439 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4547280990996113014572788645879353347336407352266222345568915997355239 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P07AtanDown ^ 2)) * q11EdgeS004G013082P07AtanH3) = N3.frac (-4547280990996113014572788645879353347336407352266222345568915997355239) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4547280990996113014572788645879353347336407352266222345568915997355239 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19108904468348462253696279307002517787457792034094980419182672568384872317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082P07AtanDown ^ 2)) * q11EdgeS004G013082P07AtanH3)) = N3.frac (19108904468348462253696279307002517787457792034094980419182672568384872317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19108904468348462253696279307002517787457792034094980419182672568384872317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19108904468348462253696279307002517787457792034094980419182672568384872317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082P07AtanDown ^ 2)) * q11EdgeS004G013082P07AtanH3)) = q11EdgeS004G013082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P07AtanDown ^ 2) 2 3 q11EdgeS004G013082P07AtanH3 q11EdgeS004G013082P07AtanH2 q11EdgeS004G013082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fc4fb75a20166765 : q11EdgeS004G013082P07AtanH1 = N3.frac (9627351423554399091616758968987410408126598716720654803017929439542112687099765531338017610171163) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G013082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P07AtanH1_exact : hsum (-q11EdgeS004G013082P07AtanDown ^ 2) 1 5 = q11EdgeS004G013082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G013082P07AtanDown = N3.frac (-22438808899) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22438808899 : Int) * (-22438808899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (503500144805841592201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P07AtanDown ^ 2) = (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) := pow_two q11EdgeS004G013082P07AtanDown
  have hBridge8 : (q11EdgeS004G013082P07AtanDown ^ 2) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P07AtanDown ^ 2)) = N3.frac (-503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P07AtanH1 = N3.frac (9627351423554399091616758968987410408126598716720654803017929439542112687099765531338017610171163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fc4fb75a20166765
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P07AtanH2 = N3.frac (19108904468348462253696279307002517787457792034094980419182672568384872317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b4d9ec784c9c03d1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-503500144805841592201 : Int) * (19108904468348462253696279307002517787457792034094980419182672568384872317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-9621336166894444188905369394748546428572077505649686391574689499542716324608825210893367999717 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P07AtanDown ^ 2)) * q11EdgeS004G013082P07AtanH2) = N3.frac (-9621336166894444188905369394748546428572077505649686391574689499542716324608825210893367999717) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-9621336166894444188905369394748546428572077505649686391574689499542716324608825210893367999717 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9627351423554399091616758968987410408126598716720654803017929439542112687099765531338017610171163 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082P07AtanDown ^ 2)) * q11EdgeS004G013082P07AtanH2)) = N3.frac (9627351423554399091616758968987410408126598716720654803017929439542112687099765531338017610171163) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9627351423554399091616758968987410408126598716720654803017929439542112687099765531338017610171163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9627351423554399091616758968987410408126598716720654803017929439542112687099765531338017610171163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082P07AtanDown ^ 2)) * q11EdgeS004G013082P07AtanH2)) = q11EdgeS004G013082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P07AtanDown ^ 2) 1 4 q11EdgeS004G013082P07AtanH2 q11EdgeS004G013082P07AtanH1 q11EdgeS004G013082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_44a6dca4248c0950 : q11EdgeS004G013082P07AtanH0 = N3.frac (8732941521276583344980701784375423107620940077410309810643658950390332700735691578643668918735175969197227044206383616397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G013082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P07AtanH0_exact : hsum (-q11EdgeS004G013082P07AtanDown ^ 2) 0 6 = q11EdgeS004G013082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G013082P07AtanDown = N3.frac (-22438808899) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22438808899 : Int) * (-22438808899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (503500144805841592201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P07AtanDown ^ 2) = (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) := pow_two q11EdgeS004G013082P07AtanDown
  have hBridge8 : (q11EdgeS004G013082P07AtanDown ^ 2) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P07AtanDown ^ 2)) = N3.frac (-503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P07AtanH0 = N3.frac (8732941521276583344980701784375423107620940077410309810643658950390332700735691578643668918735175969197227044206383616397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_44a6dca4248c0950
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P07AtanH1 = N3.frac (9627351423554399091616758968987410408126598716720654803017929439542112687099765531338017610171163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fc4fb75a20166765
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-503500144805841592201 : Int) * (9627351423554399091616758968987410408126598716720654803017929439542112687099765531338017610171163 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4847372835856365134298148232424689793542903208107642440554594935198559311529846543558765948102923308050778924055899763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P07AtanDown ^ 2)) * q11EdgeS004G013082P07AtanH1) = N3.frac (-4847372835856365134298148232424689793542903208107642440554594935198559311529846543558765948102923308050778924055899763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4847372835856365134298148232424689793542903208107642440554594935198559311529846543558765948102923308050778924055899763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8732941521276583344980701784375423107620940077410309810643658950390332700735691578643668918735175969197227044206383616397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082P07AtanDown ^ 2)) * q11EdgeS004G013082P07AtanH1)) = N3.frac (8732941521276583344980701784375423107620940077410309810643658950390332700735691578643668918735175969197227044206383616397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8732941521276583344980701784375423107620940077410309810643658950390332700735691578643668918735175969197227044206383616397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8732941521276583344980701784375423107620940077410309810643658950390332700735691578643668918735175969197227044206383616397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082P07AtanDown ^ 2)) * q11EdgeS004G013082P07AtanH1)) = q11EdgeS004G013082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P07AtanDown ^ 2) 0 5 q11EdgeS004G013082P07AtanH1 q11EdgeS004G013082P07AtanH0 q11EdgeS004G013082P07AtanH1_exact hBridge33
theorem q11EdgeS004G013082P07AtanP0_exact : (q11EdgeS004G013082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G013082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G013082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_efd769d6aa6a5759 : q11EdgeS004G013082P07AtanP1 = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G013082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P07AtanP1_exact : (q11EdgeS004G013082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G013082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G013082P07AtanP1 = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_efd769d6aa6a5759
  have hBridge2 : q11EdgeS004G013082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082P07AtanDown = N3.frac (-22438808899) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22438808899 : Int) * (-22438808899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (503500144805841592201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P07AtanDown ^ 2) = (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) := pow_two q11EdgeS004G013082P07AtanDown
  have hBridge10 : (q11EdgeS004G013082P07AtanDown ^ 2) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (503500144805841592201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (503500144805841592201 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P07AtanP0 * (q11EdgeS004G013082P07AtanDown ^ 2)) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (503500144805841592201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (503500144805841592201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P07AtanP0 * (q11EdgeS004G013082P07AtanDown ^ 2)) = q11EdgeS004G013082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P07AtanDown ^ 2) 0 q11EdgeS004G013082P07AtanP0 q11EdgeS004G013082P07AtanP1 q11EdgeS004G013082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_15eb12a76e5c6593 : q11EdgeS004G013082P07AtanP2 = N3.frac (253512395819503452078166225609042784024401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G013082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P07AtanP2_exact : (q11EdgeS004G013082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G013082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G013082P07AtanP2 = N3.frac (253512395819503452078166225609042784024401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_15eb12a76e5c6593
  have hBridge2 : q11EdgeS004G013082P07AtanP1 = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_efd769d6aa6a5759
  have hBridge3 : q11EdgeS004G013082P07AtanDown = N3.frac (-22438808899) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22438808899 : Int) * (-22438808899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (503500144805841592201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P07AtanDown ^ 2) = (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) := pow_two q11EdgeS004G013082P07AtanDown
  have hBridge10 : (q11EdgeS004G013082P07AtanDown ^ 2) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (503500144805841592201 : Int) * (503500144805841592201 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (253512395819503452078166225609042784024401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P07AtanP1 * (q11EdgeS004G013082P07AtanDown ^ 2)) = N3.frac (253512395819503452078166225609042784024401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (253512395819503452078166225609042784024401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (253512395819503452078166225609042784024401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P07AtanP1 * (q11EdgeS004G013082P07AtanDown ^ 2)) = q11EdgeS004G013082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P07AtanDown ^ 2) 1 q11EdgeS004G013082P07AtanP1 q11EdgeS004G013082P07AtanP2 q11EdgeS004G013082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_82e590d5042a371f : q11EdgeS004G013082P07AtanP3 = N3.frac (127643528005195818819732591881974903011580421035497068275296601) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G013082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P07AtanP3_exact : (q11EdgeS004G013082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G013082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G013082P07AtanP3 = N3.frac (127643528005195818819732591881974903011580421035497068275296601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_82e590d5042a371f
  have hBridge2 : q11EdgeS004G013082P07AtanP2 = N3.frac (253512395819503452078166225609042784024401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_15eb12a76e5c6593
  have hBridge3 : q11EdgeS004G013082P07AtanDown = N3.frac (-22438808899) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22438808899 : Int) * (-22438808899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (503500144805841592201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P07AtanDown ^ 2) = (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) := pow_two q11EdgeS004G013082P07AtanDown
  have hBridge10 : (q11EdgeS004G013082P07AtanDown ^ 2) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (253512395819503452078166225609042784024401 : Int) * (503500144805841592201 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (127643528005195818819732591881974903011580421035497068275296601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P07AtanP2 * (q11EdgeS004G013082P07AtanDown ^ 2)) = N3.frac (127643528005195818819732591881974903011580421035497068275296601) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127643528005195818819732591881974903011580421035497068275296601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (127643528005195818819732591881974903011580421035497068275296601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P07AtanP2 * (q11EdgeS004G013082P07AtanDown ^ 2)) = q11EdgeS004G013082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P07AtanDown ^ 2) 2 q11EdgeS004G013082P07AtanP2 q11EdgeS004G013082P07AtanP3 q11EdgeS004G013082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c0965859708d7522 : q11EdgeS004G013082P07AtanP4 = N3.frac (64268534834144591365793202092548827109939958574127919416792580884643161945363408801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G013082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P07AtanP4_exact : (q11EdgeS004G013082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G013082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G013082P07AtanP4 = N3.frac (64268534834144591365793202092548827109939958574127919416792580884643161945363408801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c0965859708d7522
  have hBridge2 : q11EdgeS004G013082P07AtanP3 = N3.frac (127643528005195818819732591881974903011580421035497068275296601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_82e590d5042a371f
  have hBridge3 : q11EdgeS004G013082P07AtanDown = N3.frac (-22438808899) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22438808899 : Int) * (-22438808899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (503500144805841592201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P07AtanDown ^ 2) = (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) := pow_two q11EdgeS004G013082P07AtanDown
  have hBridge10 : (q11EdgeS004G013082P07AtanDown ^ 2) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127643528005195818819732591881974903011580421035497068275296601 : Int) * (503500144805841592201 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (64268534834144591365793202092548827109939958574127919416792580884643161945363408801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P07AtanP3 * (q11EdgeS004G013082P07AtanDown ^ 2)) = N3.frac (64268534834144591365793202092548827109939958574127919416792580884643161945363408801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64268534834144591365793202092548827109939958574127919416792580884643161945363408801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (64268534834144591365793202092548827109939958574127919416792580884643161945363408801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P07AtanP3 * (q11EdgeS004G013082P07AtanDown ^ 2)) = q11EdgeS004G013082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P07AtanDown ^ 2) 3 q11EdgeS004G013082P07AtanP3 q11EdgeS004G013082P07AtanP4 q11EdgeS004G013082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c63a84591033b374 : q11EdgeS004G013082P07AtanP5 = N3.frac (32359216595451076308670542893882746958447584770036531591662684761425036144750719195413109261762696361001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G013082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P07AtanP5_exact : (q11EdgeS004G013082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G013082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G013082P07AtanP5 = N3.frac (32359216595451076308670542893882746958447584770036531591662684761425036144750719195413109261762696361001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c63a84591033b374
  have hBridge2 : q11EdgeS004G013082P07AtanP4 = N3.frac (64268534834144591365793202092548827109939958574127919416792580884643161945363408801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c0965859708d7522
  have hBridge3 : q11EdgeS004G013082P07AtanDown = N3.frac (-22438808899) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22438808899 : Int) * (-22438808899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (503500144805841592201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P07AtanDown ^ 2) = (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) := pow_two q11EdgeS004G013082P07AtanDown
  have hBridge10 : (q11EdgeS004G013082P07AtanDown ^ 2) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64268534834144591365793202092548827109939958574127919416792580884643161945363408801 : Int) * (503500144805841592201 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (32359216595451076308670542893882746958447584770036531591662684761425036144750719195413109261762696361001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P07AtanP4 * (q11EdgeS004G013082P07AtanDown ^ 2)) = N3.frac (32359216595451076308670542893882746958447584770036531591662684761425036144750719195413109261762696361001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32359216595451076308670542893882746958447584770036531591662684761425036144750719195413109261762696361001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (32359216595451076308670542893882746958447584770036531591662684761425036144750719195413109261762696361001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P07AtanP4 * (q11EdgeS004G013082P07AtanDown ^ 2)) = q11EdgeS004G013082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P07AtanDown ^ 2) 4 q11EdgeS004G013082P07AtanP4 q11EdgeS004G013082P07AtanP5 q11EdgeS004G013082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_efbb939347c262a9 : q11EdgeS004G013082P07AtanP6 = N3.frac (16292870241613209290025924622006359839847459940164592239951868031565206009152282911583958917456804935039110407519954522153201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G013082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P07AtanP6_exact : (q11EdgeS004G013082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G013082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G013082P07AtanP6 = N3.frac (16292870241613209290025924622006359839847459940164592239951868031565206009152282911583958917456804935039110407519954522153201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_efbb939347c262a9
  have hBridge2 : q11EdgeS004G013082P07AtanP5 = N3.frac (32359216595451076308670542893882746958447584770036531591662684761425036144750719195413109261762696361001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c63a84591033b374
  have hBridge3 : q11EdgeS004G013082P07AtanDown = N3.frac (-22438808899) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22438808899 : Int) * (-22438808899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (503500144805841592201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P07AtanDown ^ 2) = (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanDown) := pow_two q11EdgeS004G013082P07AtanDown
  have hBridge10 : (q11EdgeS004G013082P07AtanDown ^ 2) = N3.frac (503500144805841592201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32359216595451076308670542893882746958447584770036531591662684761425036144750719195413109261762696361001 : Int) * (503500144805841592201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (16292870241613209290025924622006359839847459940164592239951868031565206009152282911583958917456804935039110407519954522153201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P07AtanP5 * (q11EdgeS004G013082P07AtanDown ^ 2)) = N3.frac (16292870241613209290025924622006359839847459940164592239951868031565206009152282911583958917456804935039110407519954522153201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16292870241613209290025924622006359839847459940164592239951868031565206009152282911583958917456804935039110407519954522153201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (16292870241613209290025924622006359839847459940164592239951868031565206009152282911583958917456804935039110407519954522153201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P07AtanP5 * (q11EdgeS004G013082P07AtanDown ^ 2)) = q11EdgeS004G013082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P07AtanDown ^ 2) 5 q11EdgeS004G013082P07AtanP5 q11EdgeS004G013082P07AtanP6 q11EdgeS004G013082P07AtanP5_exact hBridge19
def q11EdgeS004G013082P07AtanSeries : QI := ⟨((-59224310552100097300794908550380268275269932699969381190499815772926478832651476356702450324038456219913102380271598595051392891161874288866788701752699927 : Rat) / (3465 * 2 ^ 507)), ((-59224310550779679780851618621411425115212284467453152487603760126555146774579086202655193708996668334098724525059468126664924228902732089013188916445271017 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS004G013082P07AtanShifted : QI := ⟨((83448385092087653615870148141126403210061718817827277614494876278529723694589633710430007733880407275819312544440463757540906792131446400396063080719787625371428090271129 : Rat) / (330448150634765625 * 2 ^ 507)), ((83448385092213578443578879232757619259470240291411758422646806203173464553955480300627118279651356557931072283988242409747902748972285561558211348745248822225734527625831 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS004G013082P07AtanPositive : QI := ⟨((134037463939304008413889651302336642092406194635082443781077111377511417077135843811157417737662789996744003080324530787463534445473816596336017279359233450756207702431129 : Rat) / (330448150634765625 * 2 ^ 507)), ((134037463939429933242290661352485932579045899110345857149191850426272541938916217048721050720234410502773641901287669419194933622560138890191460090471333617760037049215591 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS004G013082P07AtanValue : QI := ⟨((532212298039 : Rat) / 549755813888), ((66526537255 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_310f7960d73313c7 : q11EdgeS004G013082P07AtanSeries.lo = N3.frac (-59224310552100097300794908550380268275269932699969381190499815772926478832651476356702450324038456219913102380271598595051392891161874288866788701752699927) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d23df8515573549e : q11EdgeS004G013082P07AtanSeries.hi = N3.frac (-59224310550779679780851618621411425115212284467453152487603760126555146774579086202655193708996668334098724525059468126664924228902732089013188916445271017) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P07AtanSeries_exact : atser q11EdgeS004G013082P07AtanRatio = q11EdgeS004G013082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G013082P07AtanRatio q11EdgeS004G013082P07AtanDown q11EdgeS004G013082P07AtanUp q11EdgeS004G013082P07AtanH0 q11EdgeS004G013082P07AtanP6 q11EdgeS004G013082P07AtanSeries
    q11EdgeS004G013082P07AtanDown_exact q11EdgeS004G013082P07AtanUp_exact q11EdgeS004G013082P07AtanH0_exact q11EdgeS004G013082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P07AtanDown = N3.frac (-22438808899) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G013082P07AtanUp = N3.frac (-44877617797) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G013082P07AtanH0 = N3.frac (8732941521276583344980701784375423107620940077410309810643658950390332700735691578643668918735175969197227044206383616397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_44a6dca4248c0950
  have hBridge7 : q11EdgeS004G013082P07AtanP6 = N3.frac (16292870241613209290025924622006359839847459940164592239951868031565206009152282911583958917456804935039110407519954522153201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_efbb939347c262a9
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-22438808899 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22438808898 rfl
  have hBridge11 : q11EdgeS004G013082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-22438808899 : Int) * (8732941521276583344980701784375423107620940077410309810643658950390332700735691578643668918735175969197227044206383616397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-195956805922067596201668158182508423184174984927740208653417939373939596928838740041788916483724574361953688085661667084216805916903 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanH0) = N3.frac (-195956805922067596201668158182508423184174984927740208653417939373939596928838740041788916483724574361953688085661667084216805916903) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G013082P07AtanDown) = N3.frac (22438808899) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-22438808899) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (22438808899 : Int) * (16292870241613209290025924622006359839847459940164592239951868031565206009152282911583958917456804935039110407519954522153201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (365592601767762760732983189348979518408965398907911259878538319718358957496934521242615767542680161024462707525302272051766539240135699 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G013082P07AtanDown) * q11EdgeS004G013082P07AtanP6) = N3.frac (365592601767762760732983189348979518408965398907911259878538319718358957496934521242615767542680161024462707525302272051766539240135699) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (365592601767762760732983189348979518408965398907911259878538319718358957496934521242615767542680161024462707525302272051766539240135699 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (28122507828289443133306399180690732185305030685223943067579870747566073653610347787893520580206166232650977501946328619366656864625823 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G013082P07AtanDown) * q11EdgeS004G013082P07AtanP6) / (13 : Rat)) = N3.frac (28122507828289443133306399180690732185305030685223943067579870747566073653610347787893520580206166232650977501946328619366656864625823) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-195956805922067596201668158182508423184174984927740208653417939373939596928838740041788916483724574361953688085661667084216805916903 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (28122507828289443133306399180690732185305030685223943067579870747566073653610347787893520580206166232650977501946328619366656864625823 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-59224310552100097300794908550380268275269932699969381190499815772926478832651476356702450324038456219913102380271598595051392891161874288866788701752699927 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanH0) - (((-q11EdgeS004G013082P07AtanDown) * q11EdgeS004G013082P07AtanP6) / (13 : Rat))) = N3.frac (-59224310552100097300794908550380268275269932699969381190499815772926478832651476356702450324038456219913102380271598595051392891161874288866788701752699927) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-195956805922067596201668158182508423184174984927740208653417939373939596928838740041788916483724574361953688085661667084216805916903 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (28122507828289443133306399180690732185305030685223943067579870747566073653610347787893520580206166232650977501946328619366656864625823 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-59224310552100097105905929300334427361456586377782607146335953124324553374322972076069559904518746049811004759442866602780118802673816956655856629895746537 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanH0) + (((-q11EdgeS004G013082P07AtanDown) * q11EdgeS004G013082P07AtanP6) / (13 : Rat))) = N3.frac (-59224310552100097105905929300334427361456586377782607146335953124324553374322972076069559904518746049811004759442866602780118802673816956655856629895746537) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-44877617797 : Int) * 549755813888 - (-22438808899 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G013082P07AtanUp - q11EdgeS004G013082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-59224310552100097105905929300334427361456586377782607146335953124324553374322972076069559904518746049811004759442866602780118802673816956655856629895746537 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-59224310550779679780851618621411425115212284467453152487603760126555146774579086202655193708996668334098724525059468126664924228902732089013188916445271017 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanH0) + (((-q11EdgeS004G013082P07AtanDown) * q11EdgeS004G013082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G013082P07AtanUp - q11EdgeS004G013082P07AtanDown)) = N3.frac (-59224310550779679780851618621411425115212284467453152487603760126555146774579086202655193708996668334098724525059468126664924228902732089013188916445271017) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G013082P07AtanSeries.lo = N3.frac (-59224310552100097300794908550380268275269932699969381190499815772926478832651476356702450324038456219913102380271598595051392891161874288866788701752699927) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_310f7960d73313c7
  have hBridge53 : q11EdgeS004G013082P07AtanSeries.hi = N3.frac (-59224310550779679780851618621411425115212284467453152487603760126555146774579086202655193708996668334098724525059468126664924228902732089013188916445271017) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d23df8515573549e
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-59224310552100097300794908550380268275269932699969381190499815772926478832651476356702450324038456219913102380271598595051392891161874288866788701752699927 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (-59224310552100097300794908550380268275269932699969381190499815772926478832651476356702450324038456219913102380271598595051392891161874288866788701752699927 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanH0) - (((-q11EdgeS004G013082P07AtanDown) * q11EdgeS004G013082P07AtanP6) / (13 : Rat))) = q11EdgeS004G013082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-59224310550779679780851618621411425115212284467453152487603760126555146774579086202655193708996668334098724525059468126664924228902732089013188916445271017 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (-59224310550779679780851618621411425115212284467453152487603760126555146774579086202655193708996668334098724525059468126664924228902732089013188916445271017 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G013082P07AtanDown * q11EdgeS004G013082P07AtanH0) + (((-q11EdgeS004G013082P07AtanDown) * q11EdgeS004G013082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G013082P07AtanUp - q11EdgeS004G013082P07AtanDown)) = q11EdgeS004G013082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7797a3f18eefa82e : q11EdgeS004G013082P07AtanShifted.lo = N3.frac (83448385092087653615870148141126403210061718817827277614494876278529723694589633710430007733880407275819312544440463757540906792131446400396063080719787625371428090271129) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8be3a168b95afca7 : q11EdgeS004G013082P07AtanShifted.hi = N3.frac (83448385092213578443578879232757619259470240291411758422646806203173464553955480300627118279651356557931072283988242409747902748972285561558211348745248822225734527625831) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P07AtanShifted_exact : atanS q11EdgeS004G013082P07AtanReduced = q11EdgeS004G013082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G013082P07AtanReduced q11EdgeS004G013082P07AtanRatio q11EdgeS004G013082P07AtanIndex q11EdgeS004G013082P07AtanSeries q11EdgeS004G013082P07AtanShifted
    q11EdgeS004G013082P07AtanIndex_exact q11EdgeS004G013082P07AtanRatio_exact q11EdgeS004G013082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G013082P07AtanSeries.lo = N3.frac (-59224310552100097300794908550380268275269932699969381190499815772926478832651476356702450324038456219913102380271598595051392891161874288866788701752699927) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_310f7960d73313c7
  have hBridge9 : q11EdgeS004G013082P07AtanSeries.hi = N3.frac (-59224310550779679780851618621411425115212284467453152487603760126555146774579086202655193708996668334098724525059468126664924228902732089013188916445271017) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d23df8515573549e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((643501108793284386802 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (-59224310552100097300794908550380268275269932699969381190499815772926478832651476356702450324038456219913102380271598595051392891161874288866788701752699927 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (83448385092087653615870148141126403210061718817827277614494876278529723694589633710430007733880407275819312544440463757540906792131446400396063080719787625371428090271129 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G013082P07AtanSeries.lo) = N3.frac (83448385092087653615870148141126403210061718817827277614494876278529723694589633710430007733880407275819312544440463757540906792131446400396063080719787625371428090271129) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((643501108793284386803 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (-59224310550779679780851618621411425115212284467453152487603760126555146774579086202655193708996668334098724525059468126664924228902732089013188916445271017 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (83448385092213578443578879232757619259470240291411758422646806203173464553955480300627118279651356557931072283988242409747902748972285561558211348745248822225734527625831 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G013082P07AtanSeries.hi) = N3.frac (83448385092213578443578879232757619259470240291411758422646806203173464553955480300627118279651356557931072283988242409747902748972285561558211348745248822225734527625831) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G013082P07AtanShifted.lo = N3.frac (83448385092087653615870148141126403210061718817827277614494876278529723694589633710430007733880407275819312544440463757540906792131446400396063080719787625371428090271129) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7797a3f18eefa82e
  have hBridge21 : q11EdgeS004G013082P07AtanShifted.hi = N3.frac (83448385092213578443578879232757619259470240291411758422646806203173464553955480300627118279651356557931072283988242409747902748972285561558211348745248822225734527625831) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8be3a168b95afca7
  have hInt22 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (83448385092087653615870148141126403210061718817827277614494876278529723694589633710430007733880407275819312544440463757540906792131446400396063080719787625371428090271129 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (83448385092087653615870148141126403210061718817827277614494876278529723694589633710430007733880407275819312544440463757540906792131446400396063080719787625371428090271129 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G013082P07AtanSeries.lo) = q11EdgeS004G013082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (83448385092213578443578879232757619259470240291411758422646806203173464553955480300627118279651356557931072283988242409747902748972285561558211348745248822225734527625831 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (83448385092213578443578879232757619259470240291411758422646806203173464553955480300627118279651356557931072283988242409747902748972285561558211348745248822225734527625831 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G013082P07AtanSeries.hi) = q11EdgeS004G013082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G013082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f12bda43da909869 : q11EdgeS004G013082P07AtanPositive.lo = N3.frac (134037463939304008413889651302336642092406194635082443781077111377511417077135843811157417737662789996744003080324530787463534445473816596336017279359233450756207702431129) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_230e2593d6b70711 : q11EdgeS004G013082P07AtanPositive.hi = N3.frac (134037463939429933242290661352485932579045899110345857149191850426272541938916217048721050720234410502773641901287669419194933622560138890191460090471333617760037049215591) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P07AtanPositive_exact : atanP q11EdgeS004G013082P07AtanMagnitude = q11EdgeS004G013082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G013082P07AtanMagnitude q11EdgeS004G013082P07AtanReduced q11EdgeS004G013082P07AtanShifted q11EdgeS004G013082P07AtanPositive
    q11EdgeS004G013082P07AtanReduced_exact q11EdgeS004G013082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P07AtanMagnitude = N3.frac (708418970748701235803) (487476807006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (487476807006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487476807006249999999 rfl
  have hInt7 : (1 : Int) * 487476807006250000000 < (708418970748701235803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220942163742451235802 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G013082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G013082P07AtanShifted.lo = N3.frac (83448385092087653615870148141126403210061718817827277614494876278529723694589633710430007733880407275819312544440463757540906792131446400396063080719787625371428090271129) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7797a3f18eefa82e
  have hBridge24 : q11EdgeS004G013082P07AtanShifted.hi = N3.frac (83448385092213578443578879232757619259470240291411758422646806203173464553955480300627118279651356557931072283988242409747902748972285561558211348745248822225734527625831) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8be3a168b95afca7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (83448385092213578443578879232757619259470240291411758422646806203173464553955480300627118279651356557931072283988242409747902748972285561558211348745248822225734527625831 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (134037463939304008413889651302336642092406194635082443781077111377511417077135843811157417737662789996744003080324530787463534445473816596336017279359233450756207702431129 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082P07AtanShifted.hi) = N3.frac (134037463939304008413889651302336642092406194635082443781077111377511417077135843811157417737662789996744003080324530787463534445473816596336017279359233450756207702431129) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (83448385092087653615870148141126403210061718817827277614494876278529723694589633710430007733880407275819312544440463757540906792131446400396063080719787625371428090271129 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (134037463939429933242290661352485932579045899110345857149191850426272541938916217048721050720234410502773641901287669419194933622560138890191460090471333617760037049215591 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082P07AtanShifted.lo) = N3.frac (134037463939429933242290661352485932579045899110345857149191850426272541938916217048721050720234410502773641901287669419194933622560138890191460090471333617760037049215591) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G013082P07AtanPositive.lo = N3.frac (134037463939304008413889651302336642092406194635082443781077111377511417077135843811157417737662789996744003080324530787463534445473816596336017279359233450756207702431129) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f12bda43da909869
  have hBridge46 : q11EdgeS004G013082P07AtanPositive.hi = N3.frac (134037463939429933242290661352485932579045899110345857149191850426272541938916217048721050720234410502773641901287669419194933622560138890191460090471333617760037049215591) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_230e2593d6b70711
  have hInt47 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (134037463939304008413889651302336642092406194635082443781077111377511417077135843811157417737662789996744003080324530787463534445473816596336017279359233450756207702431129 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (134037463939304008413889651302336642092406194635082443781077111377511417077135843811157417737662789996744003080324530787463534445473816596336017279359233450756207702431129 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082P07AtanShifted.hi) = q11EdgeS004G013082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (134037463939429933242290661352485932579045899110345857149191850426272541938916217048721050720234410502773641901287669419194933622560138890191460090471333617760037049215591 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (134037463939429933242290661352485932579045899110345857149191850426272541938916217048721050720234410502773641901287669419194933622560138890191460090471333617760037049215591 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082P07AtanShifted.lo) = q11EdgeS004G013082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G013082P07AtanValue_exact : atanI q11EdgeS004G013082P07AtanArgument = q11EdgeS004G013082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G013082P07AtanArgument q11EdgeS004G013082P07AtanMagnitude q11EdgeS004G013082P07AtanPositive q11EdgeS004G013082P07AtanValue
    q11EdgeS004G013082P07AtanMagnitude_exact q11EdgeS004G013082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P07AtanArgument = N3.frac (708418970748701235803) (487476807006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (487476807006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487476807006249999999 rfl
  have hInt7 : (0 : Int) * 487476807006250000000 ≤ (708418970748701235803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 708418970748701235803 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G013082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082P07AtanPositive.lo = N3.frac (134037463939304008413889651302336642092406194635082443781077111377511417077135843811157417737662789996744003080324530787463534445473816596336017279359233450756207702431129) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f12bda43da909869
  have hBridge10 : q11EdgeS004G013082P07AtanPositive.hi = N3.frac (134037463939429933242290661352485932579045899110345857149191850426272541938916217048721050720234410502773641901287669419194933622560138890191460090471333617760037049215591) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_230e2593d6b70711
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1064424596078 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) ≤ (134037463939304008413889651302336642092406194635082443781077111377511417077135843811157417737662789996744003080324530787463534445473816596336017279359233450756207702431129 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 91071493249584177433722463228330343633489072071802248727990388290325757067721151716385021059798916053811820263033795569710969420733849449200635200291469036799679323439104 rfl
  have hInt13 : (134037463939304008413889651302336642092406194635082443781077111377511417077135843811157417737662789996744003080324530787463534445473816596336017279359233450756207702431129 : Int) * 1099511627776 < ((1064424596078 : Int)+1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 47384298454030710012514137107456168359072752751674551754914941182978730292413093067190795223273079851068823786062830968947939196593944580703946685660530963200320676560895 rfl
  have hBridge14 : (rdn q11EdgeS004G013082P07AtanPositive.lo) = N3.frac (1064424596078) 1099511627776 := root129_rdn_cert (1064424596078 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1064424596080 : Int)-1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) < (134037463939429933242290661352485932579045899110345857149191850426272541938916217048721050720234410502773641901287669419194933622560138890191460090471333617760037049215591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 91071514598577325509667637669236479669394806002120876085899291781942457550004155980373505863515923087473165282877283439261166985762183502438608746681318945102284367855615 rfl
  have hInt17 : (134037463939429933242290661352485932579045899110345857149191850426272541938916217048721050720234410502773641901287669419194933622560138890191460090471333617760037049215591 : Int) * 1099511627776 ≤ (1064424596080 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47384277105037561936568962666550032323167018821355924397006037691362029810130088803202310419556072817407478766219343099397741631565610527465973139270681054897715632144384 rfl
  have hBridge18 : (rup q11EdgeS004G013082P07AtanPositive.hi) = N3.frac (1064424596080) 1099511627776 := root129_rup_cert (1064424596080 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G013082P07AtanValue.lo = N3.frac (532212298039) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G013082P07AtanValue.hi = N3.frac (66526537255) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1064424596078 : Int) * 549755813888 = (532212298039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G013082P07AtanPositive.lo) = q11EdgeS004G013082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1064424596080 : Int) * 68719476736 = (66526537255 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G013082P07AtanPositive.hi) = q11EdgeS004G013082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G013082P07 : EV := ⟨⟨((-139017911683 : Rat) / 1099511627776), ((-139017911667 : Rat) / 1099511627776)⟩, ⟨((230184631355 : Rat) / 1099511627776), ((460369262737 : Rat) / 2199023255552)⟩, ⟨((532212298039 : Rat) / 549755813888), ((66526537255 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G013082P07AtU_exact : edge q11EdgeS004G013082P07U q11EdgeS004G013082Y = q11EdgeS004G013082P07 := by
  refine q11Edge082_exact q11EdgeS004G013082P07U q11EdgeS004G013082Y q11EdgeS004G013082P07LogArgument q11EdgeS004G013082P07AtanArgument q11EdgeS004G013082P07LogValue q11EdgeS004G013082P07AtanValue q11EdgeS004G013082P07
    q11EdgeS004G013082P07LogArgument_exact q11EdgeS004G013082P07AtanArgument_exact q11EdgeS004G013082P07LogValue_exact q11EdgeS004G013082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P07U = N3.frac (708418970748701235803) (697503159701457625625) := rfl
  have hBridge5 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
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
  have hInt17 : 0 < (697503159701457625625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697503159701457625624 rfl
  have hInt18 : (0 : Int) * 697503159701457625625 ≤ (708418970748701235803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 708418970748701235803 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G013082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1116005055522332201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116005055522332200 rfl
  have hInt22 : (0 : Int) * 1116005055522332201 ≤ (779962891210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779962891210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G013082P07LogValue.lo = N3.frac (230184631355) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G013082P07LogValue.hi = N3.frac (460369262737) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (230184631355 : Int) * (1099511627776 : Int) = (230184631355 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P07LogValue.lo) = N3.frac (230184631355) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (460369262737 : Int) * (2199023255552 : Int) = (460369262737 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P07LogValue.hi) = N3.frac (460369262737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G013082P07AtanValue.lo = N3.frac (532212298039) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G013082P07AtanValue.hi = N3.frac (66526537255) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((230184631355 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-869326996421 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P07LogValue.lo) - (1 : Rat)) = N3.frac (-869326996421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (697503159701457625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (766912834502252960150831759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (708418970748701235803 : Int) * (-869326996421 : Int) * (766912834502252960150831759360000 : Int) = (-615847736048624702907312858061063 : Int) * 697503159701457625625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P07LogValue.lo) - (1 : Rat))) = N3.frac (-615847736048624702907312858061063) (766912834502252960150831759360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4793205215639081000942698496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (779962891210000000 : Int) * (532212298039 : Int) * (4793205215639081000942698496 : Int) = (3243014396218880104196796875 : Int) * 1116005055522332201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G013082Y * q11EdgeS004G013082P07AtanValue.lo) = N3.frac (3243014396218880104196796875) (4793205215639081000942698496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (766912834502252960150831759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4793205215639081000942698496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (766912834502252960150831759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-615847736048624702907312858061063 : Int) * 4793205215639081000942698496 + (3243014396218880104196796875 : Int) * 766912834502252960150831759360000) * (766912834502252960150831759360000 : Int) = (-96965432653603886235825358061063 : Int) * 766912834502252960150831759360000 * 4793205215639081000942698496 := rfl
  have hBridge57 : ((q11EdgeS004G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P07AtanValue.lo)) = N3.frac (-96965432653603886235825358061063) (766912834502252960150831759360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((460369262737 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1738653992815 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1738653992815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (697503159701457625625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (306765133800901184060332703744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (708418970748701235803 : Int) * (-1738653992815 : Int) * (306765133800901184060332703744000 : Int) = (-246339094415624418720882156551089 : Int) * 697503159701457625625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P07LogValue.hi) - (1 : Rat))) = N3.frac (-246339094415624418720882156551089) (306765133800901184060332703744000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (599150651954885125117837312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (779962891210000000 : Int) * (66526537255 : Int) * (599150651954885125117837312 : Int) = (405376799528121695535546875 : Int) * 1116005055522332201 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G013082Y * q11EdgeS004G013082P07AtanValue.hi) = N3.frac (405376799528121695535546875) (599150651954885125117837312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (306765133800901184060332703744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (599150651954885125117837312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (306765133800901184060332703744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-246339094415624418720882156551089 : Int) * 599150651954885125117837312 + (405376799528121695535546875 : Int) * 306765133800901184060332703744000) * (306765133800901184060332703744000 : Int) = (-38786173057226110606682156551089 : Int) * 306765133800901184060332703744000 * 599150651954885125117837312 := rfl
  have hBridge77 : ((q11EdgeS004G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P07AtanValue.hi)) = N3.frac (-38786173057226110606682156551089) (306765133800901184060332703744000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (766912834502252960150831759360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-139017911683 : Int) * 766912834502252960150831759360000 ≤ (-96965432653603886235825358061063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 425285170901787033122566267994112 rfl
  have hInt80 : (-96965432653603886235825358061063 : Int) * 1099511627776 < ((-139017911683 : Int)+1) * 766912834502252960150831759360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341627663600465927028265491365887 rfl
  have hBridge81 : (rdn ((q11EdgeS004G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P07AtanValue.lo))) = N3.frac (-139017911683) 1099511627776 := root129_rdn_cert (-139017911683 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (306765133800901184060332703744000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-139017911667 : Int)-1) * 306765133800901184060332703744000 < (-38786173057226110606682156551089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203566632053424539633076389543935 rfl
  have hInt84 : (-38786173057226110606682156551089 : Int) * 1099511627776 ≤ (-139017911667 : Int) * 306765133800901184060332703744000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103198501747476644427256314200064 rfl
  have hBridge85 : (rup ((q11EdgeS004G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P07AtanValue.hi))) = N3.frac (-139017911667) 1099511627776 := root129_rup_cert (-139017911667 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G013082P07.g.lo = N3.frac (-139017911683) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-139017911683 : Int) * 1099511627776 = (-139017911683 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P07AtanValue.lo))) = q11EdgeS004G013082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G013082P07.g.hi = N3.frac (-139017911667) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-139017911667 : Int) * 1099511627776 = (-139017911667 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P07AtanValue.hi))) = q11EdgeS004G013082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G013082P07.l.lo = N3.frac (230184631355) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (230184631355 : Int) * 1099511627776 = (230184631355 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P07LogValue.lo) = q11EdgeS004G013082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G013082P07.l.hi = N3.frac (460369262737) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (460369262737 : Int) * 2199023255552 = (460369262737 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P07LogValue.hi) = q11EdgeS004G013082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G013082P07.a.lo = N3.frac (532212298039) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (532212298039 : Int) * 549755813888 = (532212298039 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G013082P07AtanValue.lo = q11EdgeS004G013082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G013082P07.a.hi = N3.frac (66526537255) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (66526537255 : Int) * 68719476736 = (66526537255 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G013082P07AtanValue.hi = q11EdgeS004G013082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G013082P07_exact : edge (q11EdgeS004G013082X - pinnedEdge 7) q11EdgeS004G013082Y = q11EdgeS004G013082P07 := by
  rw [q11EdgeS004G013082P07U_exact]
  exact q11EdgeS004G013082P07AtU_exact

end Li2Lean.P0.Q11Data
end
