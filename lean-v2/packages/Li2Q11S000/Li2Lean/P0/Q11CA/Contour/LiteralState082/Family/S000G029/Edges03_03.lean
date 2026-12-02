/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G029.Coordinates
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
def q11EdgeS000G029082P03U : Rat := ((2226253755259195692471 : Rat) / 1250640150594432801250)
def q11EdgeS000G029082P03LogArgument : Rat := ((4960402049971002108647866614205521206085841 : Rat) / 1564100786278865555793790730201922001562500)
def q11EdgeS000G029082P03AtanArgument : Rat := ((2226253755259195692471 : Rat) / 64778601137500000000)
theorem q11EdgeS000G029082P03U_exact : q11EdgeS000G029082X - pinnedEdge 3 = q11EdgeS000G029082P03U := by
  have hBridge1 : q11EdgeS000G029082X = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250640150594432801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031615397522864773009 : Int) * 32 - (20 : Int) * 5002560602377731205000) * (1250640150594432801250 : Int) = (2226253755259195692471 : Int) * 5002560602377731205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G029082X - pinnedEdge 3) = N3.frac (2226253755259195692471) (1250640150594432801250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G029082P03U = N3.frac (2226253755259195692471) (1250640150594432801250) := rfl
  have hInt9 : (1250640150594432801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250640150594432801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2226253755259195692471 : Int) * 1250640150594432801250 = (2226253755259195692471 : Int) * 1250640150594432801250 := rfl
  have hBridge12 : (q11EdgeS000G029082X - pinnedEdge 3) = q11EdgeS000G029082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G029082P03LogArgument_exact : q11EdgeS000G029082P03U ^ 2 + q11EdgeS000G029082Y ^ 2 = q11EdgeS000G029082P03LogArgument := by
  have hBridge1 : q11EdgeS000G029082P03U = N3.frac (2226253755259195692471) (1250640150594432801250) := rfl
  have hInt2 : (1250640150594432801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250640150594432801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564100786278865555793790730201922001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226253755259195692471 : Int) * (2226253755259195692471 : Int) * (1564100786278865555793790730201922001562500 : Int) = (4956205782805670792353960364205521206085841 : Int) * 1250640150594432801250 * 1250640150594432801250 := rfl
  have hBridge6 : (q11EdgeS000G029082P03U * q11EdgeS000G029082P03U) = N3.frac (4956205782805670792353960364205521206085841) (1564100786278865555793790730201922001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P03U ^ 2) = (q11EdgeS000G029082P03U * q11EdgeS000G029082P03U) := pow_two q11EdgeS000G029082P03U
  have hBridge8 : (q11EdgeS000G029082P03U ^ 2) = N3.frac (4956205782805670792353960364205521206085841) (1564100786278865555793790730201922001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt10 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001024503218473955708026067329230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51822880910000000 : Int) * (51822880910000000 : Int) * (1001024503218473955708026067329230081 : Int) = (2685610985812042428100000000000000 : Int) * 1000512120475546241 * 1000512120475546241 := rfl
  have hBridge14 : (q11EdgeS000G029082Y * q11EdgeS000G029082Y) = N3.frac (2685610985812042428100000000000000) (1001024503218473955708026067329230081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G029082Y ^ 2) = (q11EdgeS000G029082Y * q11EdgeS000G029082Y) := pow_two q11EdgeS000G029082Y
  have hBridge16 : (q11EdgeS000G029082Y ^ 2) = N3.frac (2685610985812042428100000000000000) (1001024503218473955708026067329230081) := hBridge15.trans hBridge14
  have hInt17 : (1564100786278865555793790730201922001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001024503218473955708026067329230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1564100786278865555793790730201922001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4956205782805670792353960364205521206085841 : Int) * 1001024503218473955708026067329230081 + (2685610985812042428100000000000000 : Int) * 1564100786278865555793790730201922001562500) * (1564100786278865555793790730201922001562500 : Int) = (4960402049971002108647866614205521206085841 : Int) * 1564100786278865555793790730201922001562500 * 1001024503218473955708026067329230081 := rfl
  have hBridge21 : ((q11EdgeS000G029082P03U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = N3.frac (4960402049971002108647866614205521206085841) (1564100786278865555793790730201922001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G029082P03LogArgument = N3.frac (4960402049971002108647866614205521206085841) (1564100786278865555793790730201922001562500) := rfl
  have hInt23 : (1564100786278865555793790730201922001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564100786278865555793790730201922001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4960402049971002108647866614205521206085841 : Int) * 1564100786278865555793790730201922001562500 = (4960402049971002108647866614205521206085841 : Int) * 1564100786278865555793790730201922001562500 := rfl
  have hBridge26 : ((q11EdgeS000G029082P03U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = q11EdgeS000G029082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G029082P03AtanArgument_exact : q11EdgeS000G029082P03U / q11EdgeS000G029082Y = q11EdgeS000G029082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G029082P03U = N3.frac (2226253755259195692471) (1250640150594432801250) := rfl
  have hBridge2 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt3 : (1250640150594432801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64778601137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51822880910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2226253755259195692471 : Int) * 1000512120475546241 * (64778601137500000000 : Int) = (2226253755259195692471 : Int) * 1250640150594432801250 * (51822880910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G029082P03U / q11EdgeS000G029082Y) = N3.frac (2226253755259195692471) (64778601137500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G029082P03AtanArgument = N3.frac (2226253755259195692471) (64778601137500000000) := rfl
  have hInt10 : (64778601137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (64778601137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2226253755259195692471 : Int) * 64778601137500000000 = (2226253755259195692471 : Int) * 64778601137500000000 := rfl
  have hBridge13 : (q11EdgeS000G029082P03U / q11EdgeS000G029082Y) = q11EdgeS000G029082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G029082P03LogK : Int := 2
def q11EdgeS000G029082P03LogDown : Rat := ((871750046453 : Rat) / 1099511627776)
def q11EdgeS000G029082P03LogUp : Rat := ((435875023227 : Rat) / 549755813888)
def q11EdgeS000G029082P03LogY : Rat := ((-227761581323 : Rat) / 1971261674229)
theorem q11EdgeS000G029082P03LogK_exact : logRed q11EdgeS000G029082P03LogArgument = q11EdgeS000G029082P03LogK := by
  have hBridge1 : q11EdgeS000G029082P03LogArgument = N3.frac (4960402049971002108647866614205521206085841) (1564100786278865555793790730201922001562500) := rfl
  have hInt2 : (1564100786278865555793790730201922001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (224881219360514347124006339992693603863261 : Int) * 4960402049971002108647866614205521206085841 + (-713190141774527444096288037555688673351675 : Int) * 1564100786278865555793790730201922001562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G029082P03LogArgument.num = (4960402049971002108647866614205521206085841 : Int) ∧ q11EdgeS000G029082P03LogArgument.den = (1564100786278865555793790730201922001562500 : Nat) := N3.canonical hInt2 (224881219360514347124006339992693603863261) (-713190141774527444096288037555688673351675) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4960402049971002108647866614205521206085841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4960402049971002108647866614205521206085841 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4960402049971002108647866614205521206085841 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564100786278865555793790730201922001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564100786278865555793790730201922001562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564100786278865555793790730201922001562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1564100786278865555793790730201922001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3128201572557731111587581460403844003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4960402049971002108647866614205521206085841 : Int) * 1 * (3128201572557731111587581460403844003125000 : Int) = (4960402049971002108647866614205521206085841 : Int) * 1564100786278865555793790730201922001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G029082P03LogArgument / pow2z (1 : Int)) = N3.frac (4960402049971002108647866614205521206085841) (3128201572557731111587581460403844003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3128201572557731111587581460403844003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3128201572557731111587581460403844003124999 rfl
  have hInt41 : (4 : Int) * 3128201572557731111587581460403844003125000 < (4960402049971002108647866614205521206085841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2368399859682081879593274001001187605757522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G029082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G029082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G029082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4960402049971002108647866614205521206085841 : Int) - (Nat.log2 1564100786278865555793790730201922001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G029082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G029082P03LogDown_exact : rdn (q11EdgeS000G029082P03LogArgument / pow2z q11EdgeS000G029082P03LogK) = q11EdgeS000G029082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G029082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G029082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P03LogArgument = N3.frac (4960402049971002108647866614205521206085841) (1564100786278865555793790730201922001562500) := rfl
  have hInt10 : (1564100786278865555793790730201922001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4960402049971002108647866614205521206085841 : Int) * 1 * (6256403145115462223175162920807688006250000 : Int) = (4960402049971002108647866614205521206085841 : Int) * 1564100786278865555793790730201922001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P03LogArgument / pow2z q11EdgeS000G029082P03LogK) = N3.frac (4960402049971002108647866614205521206085841) (6256403145115462223175162920807688006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6256403145115462223175162920807688006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871750046453 : Int) * 6256403145115462223175162920807688006250000 ≤ (4960402049971002108647866614205521206085841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3924328975829298004893246581961341164669616 rfl
  have hInt18 : (4960402049971002108647866614205521206085841 : Int) * 1099511627776 < ((871750046453 : Int)+1) * 6256403145115462223175162920807688006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2332074169286164218281916338846346841580383 rfl
  have hBridge19 : (rdn (q11EdgeS000G029082P03LogArgument / pow2z q11EdgeS000G029082P03LogK)) = N3.frac (871750046453) 1099511627776 := root129_rdn_cert (871750046453 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082P03LogDown = N3.frac (871750046453) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871750046453 : Int) * 1099511627776 = (871750046453 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G029082P03LogArgument / pow2z q11EdgeS000G029082P03LogK)) = q11EdgeS000G029082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082P03LogUp_exact : rup (q11EdgeS000G029082P03LogArgument / pow2z q11EdgeS000G029082P03LogK) = q11EdgeS000G029082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G029082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G029082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P03LogArgument = N3.frac (4960402049971002108647866614205521206085841) (1564100786278865555793790730201922001562500) := rfl
  have hInt10 : (1564100786278865555793790730201922001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4960402049971002108647866614205521206085841 : Int) * 1 * (6256403145115462223175162920807688006250000 : Int) = (4960402049971002108647866614205521206085841 : Int) * 1564100786278865555793790730201922001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P03LogArgument / pow2z q11EdgeS000G029082P03LogK) = N3.frac (4960402049971002108647866614205521206085841) (6256403145115462223175162920807688006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6256403145115462223175162920807688006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871750046454 : Int)-1) * 6256403145115462223175162920807688006250000 < (4960402049971002108647866614205521206085841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3924328975829298004893246581961341164669615 rfl
  have hInt18 : (4960402049971002108647866614205521206085841 : Int) * 1099511627776 ≤ (871750046454 : Int) * 6256403145115462223175162920807688006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2332074169286164218281916338846346841580384 rfl
  have hBridge19 : (rup (q11EdgeS000G029082P03LogArgument / pow2z q11EdgeS000G029082P03LogK)) = N3.frac (871750046454) 1099511627776 := root129_rup_cert (871750046454 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082P03LogUp = N3.frac (435875023227) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871750046454 : Int) * 549755813888 = (435875023227 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G029082P03LogArgument / pow2z q11EdgeS000G029082P03LogK)) = q11EdgeS000G029082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082P03LogY_exact : logCoordinate q11EdgeS000G029082P03LogDown = q11EdgeS000G029082P03LogY := by
  have hBridge1 : q11EdgeS000G029082P03LogDown = N3.frac (871750046453) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((871750046453 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227761581323 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G029082P03LogDown - (1 : Rat)) = N3.frac (-227761581323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((871750046453 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971261674229 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G029082P03LogDown + (1 : Rat)) = N3.frac (1971261674229) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227761581323 : Int) * 1099511627776 * (1971261674229 : Int) = (-227761581323 : Int) * 1099511627776 * (1971261674229 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G029082P03LogDown - (1 : Rat)) / (q11EdgeS000G029082P03LogDown + (1 : Rat))) = N3.frac (-227761581323) (1971261674229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G029082P03LogDown = ((q11EdgeS000G029082P03LogDown - (1 : Rat)) / (q11EdgeS000G029082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G029082P03LogDown = N3.frac (-227761581323) (1971261674229) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G029082P03LogY = N3.frac (-227761581323) (1971261674229) := rfl
  have hInt23 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227761581323 : Int) * 1971261674229 = (-227761581323 : Int) * 1971261674229 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G029082P03LogDown = q11EdgeS000G029082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G029082P03LogH0 : Rat := ((114215777646175233676975775994153599312406628429472078333375471427084429042017807352245404790971205559732965896189482162568804 : Rat) / 113705705737045396844588778495305932491201336428564006917350524721450959303646761390653391963944259874715836331903735816935795)
def q11EdgeS000G029082P03LogH1 : Rat := ((9832647448967820249293657499103545403819335867234018795829838354450480769039687126259592401953700921 : Rat) / 29261305705150328278333879205428504193861791997889891142562793366285778644190653741272331570345937995)
def q11EdgeS000G029082P03LogH2 : Rat := ((1520546828933474296344914625659659085701964521954799764248646638550723096864 : Rat) / 7530176309272972400673050727878153294720278596470266799953249901840474292195)
def q11EdgeS000G029082P03LogH3 : Rat := ((55947845966303771702581562730769648280946594974765 : Rat) / 387566814824366791393891944312349926980970107663679)
def q11EdgeS000G029082P03LogH4 : Rat := ((1600425056017263082668956 : Rat) / 14248199490375107116729617)
def q11EdgeS000G029082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082P03LogP1 : Rat := ((51875337926753542430329 : Rat) / 3885872588284120122744441)
def q11EdgeS000G029082P03LogP2 : Rat := ((2691050685014874517906360198909614135819048241 : Rat) / 15100005772377926937424361466714932220037796402481)
def q11EdgeS000G029082P03LogP3 : Rat := ((139599163663168220826203402148850940919012414781279586868494832501289 : Rat) / 58676698513815369355893901775673921777041131920547533506129220014341358121)
def q11EdgeS000G029082P03LogP4 : Rat := ((7241753789319025388202132009547853376758163294003026955285649981850457376191813091085194081 : Rat) / 228010174325846713857147110691650682030091885697843307604385402854174898526160938243680505742955361)
def q11EdgeS000G029082P03LogP5 : Rat := ((375668425003272420184206635021899839625603889321443608224183265750016689087351639486570864466699270997785385682649 : Rat) / 886018486262691403983808663599786486944425998144654599355978114712604877690753984862234223095669557465318205183665473898201)
def q11EdgeS000G029082P03LogP6 : Rat := ((19487926495456026550866415929256065332720536571660082906995815023372351576490402473623181660548903707796487117068102854150035928186661521 : Rat) / 3442954948481182774914715775399438967269903666768342540305744282791317230274232647309981312166965562763914133834860730637691785250465792754772650641)
theorem q11EdgeS000G029082P03LogH6_exact : hsum (q11EdgeS000G029082P03LogY ^ 2) 6 0 = q11EdgeS000G029082P03LogH6 := by
  have hBridge1 : q11EdgeS000G029082P03LogY = N3.frac (-227761581323) (1971261674229) := rfl
  have hInt2 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227761581323 : Int) * (-227761581323 : Int) * (3885872588284120122744441 : Int) = (51875337926753542430329 : Int) * 1971261674229 * 1971261674229 := rfl
  have hBridge6 : (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) = N3.frac (51875337926753542430329) (3885872588284120122744441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P03LogY ^ 2) = (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) := pow_two q11EdgeS000G029082P03LogY
  have hBridge8 : (q11EdgeS000G029082P03LogY ^ 2) = N3.frac (51875337926753542430329) (3885872588284120122744441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G029082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G029082P03LogH5_exact : hsum (q11EdgeS000G029082P03LogY ^ 2) 5 1 = q11EdgeS000G029082P03LogH5 := by
  have hBridge1 : q11EdgeS000G029082P03LogY = N3.frac (-227761581323) (1971261674229) := rfl
  have hInt2 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227761581323 : Int) * (-227761581323 : Int) * (3885872588284120122744441 : Int) = (51875337926753542430329 : Int) * 1971261674229 * 1971261674229 := rfl
  have hBridge6 : (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) = N3.frac (51875337926753542430329) (3885872588284120122744441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P03LogY ^ 2) = (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) := pow_two q11EdgeS000G029082P03LogY
  have hBridge8 : (q11EdgeS000G029082P03LogY ^ 2) = N3.frac (51875337926753542430329) (3885872588284120122744441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51875337926753542430329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3885872588284120122744441 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G029082P03LogY ^ 2) * q11EdgeS000G029082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082P03LogY ^ 2) * q11EdgeS000G029082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082P03LogY ^ 2) * q11EdgeS000G029082P03LogH6)) = q11EdgeS000G029082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P03LogY ^ 2) 5 0 q11EdgeS000G029082P03LogH6 q11EdgeS000G029082P03LogH5 q11EdgeS000G029082P03LogH6_exact hBridge32
theorem q11EdgeS000G029082P03LogH4_exact : hsum (q11EdgeS000G029082P03LogY ^ 2) 4 2 = q11EdgeS000G029082P03LogH4 := by
  have hBridge1 : q11EdgeS000G029082P03LogY = N3.frac (-227761581323) (1971261674229) := rfl
  have hInt2 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227761581323 : Int) * (-227761581323 : Int) * (3885872588284120122744441 : Int) = (51875337926753542430329 : Int) * 1971261674229 * 1971261674229 := rfl
  have hBridge6 : (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) = N3.frac (51875337926753542430329) (3885872588284120122744441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P03LogY ^ 2) = (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) := pow_two q11EdgeS000G029082P03LogY
  have hBridge8 : (q11EdgeS000G029082P03LogY ^ 2) = N3.frac (51875337926753542430329) (3885872588284120122744441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P03LogH4 = N3.frac (1600425056017263082668956) (14248199490375107116729617) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42744598471125321350188851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51875337926753542430329 : Int) * (1 : Int) * (42744598471125321350188851 : Int) = (51875337926753542430329 : Int) * 3885872588284120122744441 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G029082P03LogY ^ 2) * q11EdgeS000G029082P03LogH5) = N3.frac (51875337926753542430329) (42744598471125321350188851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42744598471125321350188851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14248199490375107116729617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42744598471125321350188851 + (51875337926753542430329 : Int) * 9) * (14248199490375107116729617 : Int) = (1600425056017263082668956 : Int) * 9 * 42744598471125321350188851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082P03LogY ^ 2) * q11EdgeS000G029082P03LogH5)) = N3.frac (1600425056017263082668956) (14248199490375107116729617) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14248199490375107116729617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14248199490375107116729617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1600425056017263082668956 : Int) * 14248199490375107116729617 = (1600425056017263082668956 : Int) * 14248199490375107116729617 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082P03LogY ^ 2) * q11EdgeS000G029082P03LogH5)) = q11EdgeS000G029082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P03LogY ^ 2) 4 1 q11EdgeS000G029082P03LogH5 q11EdgeS000G029082P03LogH4 q11EdgeS000G029082P03LogH5_exact hBridge32
theorem q11EdgeS000G029082P03LogH3_exact : hsum (q11EdgeS000G029082P03LogY ^ 2) 3 3 = q11EdgeS000G029082P03LogH3 := by
  have hBridge1 : q11EdgeS000G029082P03LogY = N3.frac (-227761581323) (1971261674229) := rfl
  have hInt2 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227761581323 : Int) * (-227761581323 : Int) * (3885872588284120122744441 : Int) = (51875337926753542430329 : Int) * 1971261674229 * 1971261674229 := rfl
  have hBridge6 : (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) = N3.frac (51875337926753542430329) (3885872588284120122744441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P03LogY ^ 2) = (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) := pow_two q11EdgeS000G029082P03LogY
  have hBridge8 : (q11EdgeS000G029082P03LogY ^ 2) = N3.frac (51875337926753542430329) (3885872588284120122744441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P03LogH3 = N3.frac (55947845966303771702581562730769648280946594974765) (387566814824366791393891944312349926980970107663679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P03LogH4 = N3.frac (1600425056017263082668956) (14248199490375107116729617) := rfl
  have hInt19 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14248199490375107116729617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55366687832052398770555992044621418140138586809097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51875337926753542430329 : Int) * (1600425056017263082668956 : Int) * (55366687832052398770555992044621418140138586809097 : Int) = (83022590607338990289367240878318591544001166524 : Int) * 3885872588284120122744441 * 14248199490375107116729617 := rfl
  have hBridge23 : ((q11EdgeS000G029082P03LogY ^ 2) * q11EdgeS000G029082P03LogH4) = N3.frac (83022590607338990289367240878318591544001166524) (55366687832052398770555992044621418140138586809097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55366687832052398770555992044621418140138586809097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (387566814824366791393891944312349926980970107663679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55366687832052398770555992044621418140138586809097 + (83022590607338990289367240878318591544001166524 : Int) * 7) * (387566814824366791393891944312349926980970107663679 : Int) = (55947845966303771702581562730769648280946594974765 : Int) * 7 * 55366687832052398770555992044621418140138586809097 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082P03LogY ^ 2) * q11EdgeS000G029082P03LogH4)) = N3.frac (55947845966303771702581562730769648280946594974765) (387566814824366791393891944312349926980970107663679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (387566814824366791393891944312349926980970107663679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (387566814824366791393891944312349926980970107663679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55947845966303771702581562730769648280946594974765 : Int) * 387566814824366791393891944312349926980970107663679 = (55947845966303771702581562730769648280946594974765 : Int) * 387566814824366791393891944312349926980970107663679 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082P03LogY ^ 2) * q11EdgeS000G029082P03LogH4)) = q11EdgeS000G029082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P03LogY ^ 2) 3 2 q11EdgeS000G029082P03LogH4 q11EdgeS000G029082P03LogH3 q11EdgeS000G029082P03LogH4_exact hBridge32
theorem q11EdgeS000G029082P03LogH2_exact : hsum (q11EdgeS000G029082P03LogY ^ 2) 2 4 = q11EdgeS000G029082P03LogH2 := by
  have hBridge1 : q11EdgeS000G029082P03LogY = N3.frac (-227761581323) (1971261674229) := rfl
  have hInt2 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227761581323 : Int) * (-227761581323 : Int) * (3885872588284120122744441 : Int) = (51875337926753542430329 : Int) * 1971261674229 * 1971261674229 := rfl
  have hBridge6 : (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) = N3.frac (51875337926753542430329) (3885872588284120122744441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P03LogY ^ 2) = (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) := pow_two q11EdgeS000G029082P03LogY
  have hBridge8 : (q11EdgeS000G029082P03LogY ^ 2) = N3.frac (51875337926753542430329) (3885872588284120122744441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P03LogH2 = N3.frac (1520546828933474296344914625659659085701964521954799764248646638550723096864) (7530176309272972400673050727878153294720278596470266799953249901840474292195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P03LogH3 = N3.frac (55947845966303771702581562730769648280946594974765) (387566814824366791393891944312349926980970107663679) := rfl
  have hInt19 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (387566814824366791393891944312349926980970107663679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1506035261854594480134610145575630658944055719294053359990649980368094858439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51875337926753542430329 : Int) * (55947845966303771702581562730769648280946594974765 : Int) * (1506035261854594480134610145575630658944055719294053359990649980368094858439 : Int) = (2902313415775963242060896016805685351581760532149280851599331636525647685 : Int) * 3885872588284120122744441 * 387566814824366791393891944312349926980970107663679 := rfl
  have hBridge23 : ((q11EdgeS000G029082P03LogY ^ 2) * q11EdgeS000G029082P03LogH3) = N3.frac (2902313415775963242060896016805685351581760532149280851599331636525647685) (1506035261854594480134610145575630658944055719294053359990649980368094858439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1506035261854594480134610145575630658944055719294053359990649980368094858439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7530176309272972400673050727878153294720278596470266799953249901840474292195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1506035261854594480134610145575630658944055719294053359990649980368094858439 + (2902313415775963242060896016805685351581760532149280851599331636525647685 : Int) * 5) * (7530176309272972400673050727878153294720278596470266799953249901840474292195 : Int) = (1520546828933474296344914625659659085701964521954799764248646638550723096864 : Int) * 5 * 1506035261854594480134610145575630658944055719294053359990649980368094858439 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082P03LogY ^ 2) * q11EdgeS000G029082P03LogH3)) = N3.frac (1520546828933474296344914625659659085701964521954799764248646638550723096864) (7530176309272972400673050727878153294720278596470266799953249901840474292195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7530176309272972400673050727878153294720278596470266799953249901840474292195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7530176309272972400673050727878153294720278596470266799953249901840474292195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1520546828933474296344914625659659085701964521954799764248646638550723096864 : Int) * 7530176309272972400673050727878153294720278596470266799953249901840474292195 = (1520546828933474296344914625659659085701964521954799764248646638550723096864 : Int) * 7530176309272972400673050727878153294720278596470266799953249901840474292195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082P03LogY ^ 2) * q11EdgeS000G029082P03LogH3)) = q11EdgeS000G029082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P03LogY ^ 2) 2 3 q11EdgeS000G029082P03LogH3 q11EdgeS000G029082P03LogH2 q11EdgeS000G029082P03LogH3_exact hBridge32
theorem q11EdgeS000G029082P03LogH1_exact : hsum (q11EdgeS000G029082P03LogY ^ 2) 1 5 = q11EdgeS000G029082P03LogH1 := by
  have hBridge1 : q11EdgeS000G029082P03LogY = N3.frac (-227761581323) (1971261674229) := rfl
  have hInt2 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227761581323 : Int) * (-227761581323 : Int) * (3885872588284120122744441 : Int) = (51875337926753542430329 : Int) * 1971261674229 * 1971261674229 := rfl
  have hBridge6 : (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) = N3.frac (51875337926753542430329) (3885872588284120122744441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P03LogY ^ 2) = (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) := pow_two q11EdgeS000G029082P03LogY
  have hBridge8 : (q11EdgeS000G029082P03LogY ^ 2) = N3.frac (51875337926753542430329) (3885872588284120122744441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P03LogH1 = N3.frac (9832647448967820249293657499103545403819335867234018795829838354450480769039687126259592401953700921) (29261305705150328278333879205428504193861791997889891142562793366285778644190653741272331570345937995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P03LogH2 = N3.frac (1520546828933474296344914625659659085701964521954799764248646638550723096864) (7530176309272972400673050727878153294720278596470266799953249901840474292195) := rfl
  have hInt19 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7530176309272972400673050727878153294720278596470266799953249901840474292195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29261305705150328278333879205428504193861791997889891142562793366285778644190653741272331570345937995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51875337926753542430329 : Int) * (1520546828933474296344914625659659085701964521954799764248646638550723096864 : Int) * (29261305705150328278333879205428504193861791997889891142562793366285778644190653741272331570345937995 : Int) = (78878880584377489849031097294044005865405201270721748308907232355221220976135879168815211838388256 : Int) * 3885872588284120122744441 * 7530176309272972400673050727878153294720278596470266799953249901840474292195 := rfl
  have hBridge23 : ((q11EdgeS000G029082P03LogY ^ 2) * q11EdgeS000G029082P03LogH2) = N3.frac (78878880584377489849031097294044005865405201270721748308907232355221220976135879168815211838388256) (29261305705150328278333879205428504193861791997889891142562793366285778644190653741272331570345937995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29261305705150328278333879205428504193861791997889891142562793366285778644190653741272331570345937995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29261305705150328278333879205428504193861791997889891142562793366285778644190653741272331570345937995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29261305705150328278333879205428504193861791997889891142562793366285778644190653741272331570345937995 + (78878880584377489849031097294044005865405201270721748308907232355221220976135879168815211838388256 : Int) * 3) * (29261305705150328278333879205428504193861791997889891142562793366285778644190653741272331570345937995 : Int) = (9832647448967820249293657499103545403819335867234018795829838354450480769039687126259592401953700921 : Int) * 3 * 29261305705150328278333879205428504193861791997889891142562793366285778644190653741272331570345937995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082P03LogY ^ 2) * q11EdgeS000G029082P03LogH2)) = N3.frac (9832647448967820249293657499103545403819335867234018795829838354450480769039687126259592401953700921) (29261305705150328278333879205428504193861791997889891142562793366285778644190653741272331570345937995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29261305705150328278333879205428504193861791997889891142562793366285778644190653741272331570345937995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29261305705150328278333879205428504193861791997889891142562793366285778644190653741272331570345937995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9832647448967820249293657499103545403819335867234018795829838354450480769039687126259592401953700921 : Int) * 29261305705150328278333879205428504193861791997889891142562793366285778644190653741272331570345937995 = (9832647448967820249293657499103545403819335867234018795829838354450480769039687126259592401953700921 : Int) * 29261305705150328278333879205428504193861791997889891142562793366285778644190653741272331570345937995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082P03LogY ^ 2) * q11EdgeS000G029082P03LogH2)) = q11EdgeS000G029082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P03LogY ^ 2) 1 4 q11EdgeS000G029082P03LogH2 q11EdgeS000G029082P03LogH1 q11EdgeS000G029082P03LogH2_exact hBridge32
theorem q11EdgeS000G029082P03LogH0_exact : hsum (q11EdgeS000G029082P03LogY ^ 2) 0 6 = q11EdgeS000G029082P03LogH0 := by
  have hBridge1 : q11EdgeS000G029082P03LogY = N3.frac (-227761581323) (1971261674229) := rfl
  have hInt2 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227761581323 : Int) * (-227761581323 : Int) * (3885872588284120122744441 : Int) = (51875337926753542430329 : Int) * 1971261674229 * 1971261674229 := rfl
  have hBridge6 : (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) = N3.frac (51875337926753542430329) (3885872588284120122744441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P03LogY ^ 2) = (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) := pow_two q11EdgeS000G029082P03LogY
  have hBridge8 : (q11EdgeS000G029082P03LogY ^ 2) = N3.frac (51875337926753542430329) (3885872588284120122744441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P03LogH0 = N3.frac (114215777646175233676975775994153599312406628429472078333375471427084429042017807352245404790971205559732965896189482162568804) (113705705737045396844588778495305932491201336428564006917350524721450959303646761390653391963944259874715836331903735816935795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P03LogH1 = N3.frac (9832647448967820249293657499103545403819335867234018795829838354450480769039687126259592401953700921) (29261305705150328278333879205428504193861791997889891142562793366285778644190653741272331570345937995) := rfl
  have hInt19 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29261305705150328278333879205428504193861791997889891142562793366285778644190653741272331570345937995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (113705705737045396844588778495305932491201336428564006917350524721450959303646761390653391963944259874715836331903735816935795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51875337926753542430329 : Int) * (9832647448967820249293657499103545403819335867234018795829838354450480769039687126259592401953700921 : Int) * (113705705737045396844588778495305932491201336428564006917350524721450959303646761390653391963944259874715836331903735816935795 : Int) = (510071909129836832386997498847666821205292000908071416024946705633469738371045961592012827026945685017129564285746345633009 : Int) * 3885872588284120122744441 * 29261305705150328278333879205428504193861791997889891142562793366285778644190653741272331570345937995 := rfl
  have hBridge23 : ((q11EdgeS000G029082P03LogY ^ 2) * q11EdgeS000G029082P03LogH1) = N3.frac (510071909129836832386997498847666821205292000908071416024946705633469738371045961592012827026945685017129564285746345633009) (113705705737045396844588778495305932491201336428564006917350524721450959303646761390653391963944259874715836331903735816935795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113705705737045396844588778495305932491201336428564006917350524721450959303646761390653391963944259874715836331903735816935795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113705705737045396844588778495305932491201336428564006917350524721450959303646761390653391963944259874715836331903735816935795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 113705705737045396844588778495305932491201336428564006917350524721450959303646761390653391963944259874715836331903735816935795 + (510071909129836832386997498847666821205292000908071416024946705633469738371045961592012827026945685017129564285746345633009 : Int) * 1) * (113705705737045396844588778495305932491201336428564006917350524721450959303646761390653391963944259874715836331903735816935795 : Int) = (114215777646175233676975775994153599312406628429472078333375471427084429042017807352245404790971205559732965896189482162568804 : Int) * 1 * 113705705737045396844588778495305932491201336428564006917350524721450959303646761390653391963944259874715836331903735816935795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082P03LogY ^ 2) * q11EdgeS000G029082P03LogH1)) = N3.frac (114215777646175233676975775994153599312406628429472078333375471427084429042017807352245404790971205559732965896189482162568804) (113705705737045396844588778495305932491201336428564006917350524721450959303646761390653391963944259874715836331903735816935795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113705705737045396844588778495305932491201336428564006917350524721450959303646761390653391963944259874715836331903735816935795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113705705737045396844588778495305932491201336428564006917350524721450959303646761390653391963944259874715836331903735816935795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114215777646175233676975775994153599312406628429472078333375471427084429042017807352245404790971205559732965896189482162568804 : Int) * 113705705737045396844588778495305932491201336428564006917350524721450959303646761390653391963944259874715836331903735816935795 = (114215777646175233676975775994153599312406628429472078333375471427084429042017807352245404790971205559732965896189482162568804 : Int) * 113705705737045396844588778495305932491201336428564006917350524721450959303646761390653391963944259874715836331903735816935795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082P03LogY ^ 2) * q11EdgeS000G029082P03LogH1)) = q11EdgeS000G029082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P03LogY ^ 2) 0 5 q11EdgeS000G029082P03LogH1 q11EdgeS000G029082P03LogH0 q11EdgeS000G029082P03LogH1_exact hBridge32
theorem q11EdgeS000G029082P03LogP0_exact : (q11EdgeS000G029082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G029082P03LogP0 := by
  have hBridge1 : q11EdgeS000G029082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G029082P03LogP1_exact : (q11EdgeS000G029082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G029082P03LogP1 := by
  have hBridge1 : q11EdgeS000G029082P03LogP1 = N3.frac (51875337926753542430329) (3885872588284120122744441) := rfl
  have hBridge2 : q11EdgeS000G029082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082P03LogY = N3.frac (-227761581323) (1971261674229) := rfl
  have hInt4 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227761581323 : Int) * (-227761581323 : Int) * (3885872588284120122744441 : Int) = (51875337926753542430329 : Int) * 1971261674229 * 1971261674229 := rfl
  have hBridge8 : (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) = N3.frac (51875337926753542430329) (3885872588284120122744441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P03LogY ^ 2) = (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) := pow_two q11EdgeS000G029082P03LogY
  have hBridge10 : (q11EdgeS000G029082P03LogY ^ 2) = N3.frac (51875337926753542430329) (3885872588284120122744441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51875337926753542430329 : Int) * (3885872588284120122744441 : Int) = (51875337926753542430329 : Int) * 1 * 3885872588284120122744441 := rfl
  have hBridge15 : (q11EdgeS000G029082P03LogP0 * (q11EdgeS000G029082P03LogY ^ 2)) = N3.frac (51875337926753542430329) (3885872588284120122744441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51875337926753542430329 : Int) * 3885872588284120122744441 = (51875337926753542430329 : Int) * 3885872588284120122744441 := rfl
  have hBridge19 : (q11EdgeS000G029082P03LogP0 * (q11EdgeS000G029082P03LogY ^ 2)) = q11EdgeS000G029082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P03LogY ^ 2) 0 q11EdgeS000G029082P03LogP0 q11EdgeS000G029082P03LogP1 q11EdgeS000G029082P03LogP0_exact hBridge19
theorem q11EdgeS000G029082P03LogP2_exact : (q11EdgeS000G029082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G029082P03LogP2 := by
  have hBridge1 : q11EdgeS000G029082P03LogP2 = N3.frac (2691050685014874517906360198909614135819048241) (15100005772377926937424361466714932220037796402481) := rfl
  have hBridge2 : q11EdgeS000G029082P03LogP1 = N3.frac (51875337926753542430329) (3885872588284120122744441) := rfl
  have hBridge3 : q11EdgeS000G029082P03LogY = N3.frac (-227761581323) (1971261674229) := rfl
  have hInt4 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227761581323 : Int) * (-227761581323 : Int) * (3885872588284120122744441 : Int) = (51875337926753542430329 : Int) * 1971261674229 * 1971261674229 := rfl
  have hBridge8 : (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) = N3.frac (51875337926753542430329) (3885872588284120122744441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P03LogY ^ 2) = (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) := pow_two q11EdgeS000G029082P03LogY
  have hBridge10 : (q11EdgeS000G029082P03LogY ^ 2) = N3.frac (51875337926753542430329) (3885872588284120122744441) := hBridge9.trans hBridge8
  have hInt11 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15100005772377926937424361466714932220037796402481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51875337926753542430329 : Int) * (51875337926753542430329 : Int) * (15100005772377926937424361466714932220037796402481 : Int) = (2691050685014874517906360198909614135819048241 : Int) * 3885872588284120122744441 * 3885872588284120122744441 := rfl
  have hBridge15 : (q11EdgeS000G029082P03LogP1 * (q11EdgeS000G029082P03LogY ^ 2)) = N3.frac (2691050685014874517906360198909614135819048241) (15100005772377926937424361466714932220037796402481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15100005772377926937424361466714932220037796402481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15100005772377926937424361466714932220037796402481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2691050685014874517906360198909614135819048241 : Int) * 15100005772377926937424361466714932220037796402481 = (2691050685014874517906360198909614135819048241 : Int) * 15100005772377926937424361466714932220037796402481 := rfl
  have hBridge19 : (q11EdgeS000G029082P03LogP1 * (q11EdgeS000G029082P03LogY ^ 2)) = q11EdgeS000G029082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P03LogY ^ 2) 1 q11EdgeS000G029082P03LogP1 q11EdgeS000G029082P03LogP2 q11EdgeS000G029082P03LogP1_exact hBridge19
theorem q11EdgeS000G029082P03LogP3_exact : (q11EdgeS000G029082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G029082P03LogP3 := by
  have hBridge1 : q11EdgeS000G029082P03LogP3 = N3.frac (139599163663168220826203402148850940919012414781279586868494832501289) (58676698513815369355893901775673921777041131920547533506129220014341358121) := rfl
  have hBridge2 : q11EdgeS000G029082P03LogP2 = N3.frac (2691050685014874517906360198909614135819048241) (15100005772377926937424361466714932220037796402481) := rfl
  have hBridge3 : q11EdgeS000G029082P03LogY = N3.frac (-227761581323) (1971261674229) := rfl
  have hInt4 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227761581323 : Int) * (-227761581323 : Int) * (3885872588284120122744441 : Int) = (51875337926753542430329 : Int) * 1971261674229 * 1971261674229 := rfl
  have hBridge8 : (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) = N3.frac (51875337926753542430329) (3885872588284120122744441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P03LogY ^ 2) = (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) := pow_two q11EdgeS000G029082P03LogY
  have hBridge10 : (q11EdgeS000G029082P03LogY ^ 2) = N3.frac (51875337926753542430329) (3885872588284120122744441) := hBridge9.trans hBridge8
  have hInt11 : (15100005772377926937424361466714932220037796402481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58676698513815369355893901775673921777041131920547533506129220014341358121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2691050685014874517906360198909614135819048241 : Int) * (51875337926753542430329 : Int) * (58676698513815369355893901775673921777041131920547533506129220014341358121 : Int) = (139599163663168220826203402148850940919012414781279586868494832501289 : Int) * 15100005772377926937424361466714932220037796402481 * 3885872588284120122744441 := rfl
  have hBridge15 : (q11EdgeS000G029082P03LogP2 * (q11EdgeS000G029082P03LogY ^ 2)) = N3.frac (139599163663168220826203402148850940919012414781279586868494832501289) (58676698513815369355893901775673921777041131920547533506129220014341358121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58676698513815369355893901775673921777041131920547533506129220014341358121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58676698513815369355893901775673921777041131920547533506129220014341358121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139599163663168220826203402148850940919012414781279586868494832501289 : Int) * 58676698513815369355893901775673921777041131920547533506129220014341358121 = (139599163663168220826203402148850940919012414781279586868494832501289 : Int) * 58676698513815369355893901775673921777041131920547533506129220014341358121 := rfl
  have hBridge19 : (q11EdgeS000G029082P03LogP2 * (q11EdgeS000G029082P03LogY ^ 2)) = q11EdgeS000G029082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P03LogY ^ 2) 2 q11EdgeS000G029082P03LogP2 q11EdgeS000G029082P03LogP3 q11EdgeS000G029082P03LogP2_exact hBridge19
theorem q11EdgeS000G029082P03LogP4_exact : (q11EdgeS000G029082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G029082P03LogP4 := by
  have hBridge1 : q11EdgeS000G029082P03LogP4 = N3.frac (7241753789319025388202132009547853376758163294003026955285649981850457376191813091085194081) (228010174325846713857147110691650682030091885697843307604385402854174898526160938243680505742955361) := rfl
  have hBridge2 : q11EdgeS000G029082P03LogP3 = N3.frac (139599163663168220826203402148850940919012414781279586868494832501289) (58676698513815369355893901775673921777041131920547533506129220014341358121) := rfl
  have hBridge3 : q11EdgeS000G029082P03LogY = N3.frac (-227761581323) (1971261674229) := rfl
  have hInt4 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227761581323 : Int) * (-227761581323 : Int) * (3885872588284120122744441 : Int) = (51875337926753542430329 : Int) * 1971261674229 * 1971261674229 := rfl
  have hBridge8 : (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) = N3.frac (51875337926753542430329) (3885872588284120122744441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P03LogY ^ 2) = (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) := pow_two q11EdgeS000G029082P03LogY
  have hBridge10 : (q11EdgeS000G029082P03LogY ^ 2) = N3.frac (51875337926753542430329) (3885872588284120122744441) := hBridge9.trans hBridge8
  have hInt11 : (58676698513815369355893901775673921777041131920547533506129220014341358121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228010174325846713857147110691650682030091885697843307604385402854174898526160938243680505742955361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139599163663168220826203402148850940919012414781279586868494832501289 : Int) * (51875337926753542430329 : Int) * (228010174325846713857147110691650682030091885697843307604385402854174898526160938243680505742955361 : Int) = (7241753789319025388202132009547853376758163294003026955285649981850457376191813091085194081 : Int) * 58676698513815369355893901775673921777041131920547533506129220014341358121 * 3885872588284120122744441 := rfl
  have hBridge15 : (q11EdgeS000G029082P03LogP3 * (q11EdgeS000G029082P03LogY ^ 2)) = N3.frac (7241753789319025388202132009547853376758163294003026955285649981850457376191813091085194081) (228010174325846713857147110691650682030091885697843307604385402854174898526160938243680505742955361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228010174325846713857147110691650682030091885697843307604385402854174898526160938243680505742955361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228010174325846713857147110691650682030091885697843307604385402854174898526160938243680505742955361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7241753789319025388202132009547853376758163294003026955285649981850457376191813091085194081 : Int) * 228010174325846713857147110691650682030091885697843307604385402854174898526160938243680505742955361 = (7241753789319025388202132009547853376758163294003026955285649981850457376191813091085194081 : Int) * 228010174325846713857147110691650682030091885697843307604385402854174898526160938243680505742955361 := rfl
  have hBridge19 : (q11EdgeS000G029082P03LogP3 * (q11EdgeS000G029082P03LogY ^ 2)) = q11EdgeS000G029082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P03LogY ^ 2) 3 q11EdgeS000G029082P03LogP3 q11EdgeS000G029082P03LogP4 q11EdgeS000G029082P03LogP3_exact hBridge19
theorem q11EdgeS000G029082P03LogP5_exact : (q11EdgeS000G029082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G029082P03LogP5 := by
  have hBridge1 : q11EdgeS000G029082P03LogP5 = N3.frac (375668425003272420184206635021899839625603889321443608224183265750016689087351639486570864466699270997785385682649) (886018486262691403983808663599786486944425998144654599355978114712604877690753984862234223095669557465318205183665473898201) := rfl
  have hBridge2 : q11EdgeS000G029082P03LogP4 = N3.frac (7241753789319025388202132009547853376758163294003026955285649981850457376191813091085194081) (228010174325846713857147110691650682030091885697843307604385402854174898526160938243680505742955361) := rfl
  have hBridge3 : q11EdgeS000G029082P03LogY = N3.frac (-227761581323) (1971261674229) := rfl
  have hInt4 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227761581323 : Int) * (-227761581323 : Int) * (3885872588284120122744441 : Int) = (51875337926753542430329 : Int) * 1971261674229 * 1971261674229 := rfl
  have hBridge8 : (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) = N3.frac (51875337926753542430329) (3885872588284120122744441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P03LogY ^ 2) = (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) := pow_two q11EdgeS000G029082P03LogY
  have hBridge10 : (q11EdgeS000G029082P03LogY ^ 2) = N3.frac (51875337926753542430329) (3885872588284120122744441) := hBridge9.trans hBridge8
  have hInt11 : (228010174325846713857147110691650682030091885697843307604385402854174898526160938243680505742955361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (886018486262691403983808663599786486944425998144654599355978114712604877690753984862234223095669557465318205183665473898201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7241753789319025388202132009547853376758163294003026955285649981850457376191813091085194081 : Int) * (51875337926753542430329 : Int) * (886018486262691403983808663599786486944425998144654599355978114712604877690753984862234223095669557465318205183665473898201 : Int) = (375668425003272420184206635021899839625603889321443608224183265750016689087351639486570864466699270997785385682649 : Int) * 228010174325846713857147110691650682030091885697843307604385402854174898526160938243680505742955361 * 3885872588284120122744441 := rfl
  have hBridge15 : (q11EdgeS000G029082P03LogP4 * (q11EdgeS000G029082P03LogY ^ 2)) = N3.frac (375668425003272420184206635021899839625603889321443608224183265750016689087351639486570864466699270997785385682649) (886018486262691403983808663599786486944425998144654599355978114712604877690753984862234223095669557465318205183665473898201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (886018486262691403983808663599786486944425998144654599355978114712604877690753984862234223095669557465318205183665473898201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (886018486262691403983808663599786486944425998144654599355978114712604877690753984862234223095669557465318205183665473898201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (375668425003272420184206635021899839625603889321443608224183265750016689087351639486570864466699270997785385682649 : Int) * 886018486262691403983808663599786486944425998144654599355978114712604877690753984862234223095669557465318205183665473898201 = (375668425003272420184206635021899839625603889321443608224183265750016689087351639486570864466699270997785385682649 : Int) * 886018486262691403983808663599786486944425998144654599355978114712604877690753984862234223095669557465318205183665473898201 := rfl
  have hBridge19 : (q11EdgeS000G029082P03LogP4 * (q11EdgeS000G029082P03LogY ^ 2)) = q11EdgeS000G029082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P03LogY ^ 2) 4 q11EdgeS000G029082P03LogP4 q11EdgeS000G029082P03LogP5 q11EdgeS000G029082P03LogP4_exact hBridge19
theorem q11EdgeS000G029082P03LogP6_exact : (q11EdgeS000G029082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G029082P03LogP6 := by
  have hBridge1 : q11EdgeS000G029082P03LogP6 = N3.frac (19487926495456026550866415929256065332720536571660082906995815023372351576490402473623181660548903707796487117068102854150035928186661521) (3442954948481182774914715775399438967269903666768342540305744282791317230274232647309981312166965562763914133834860730637691785250465792754772650641) := rfl
  have hBridge2 : q11EdgeS000G029082P03LogP5 = N3.frac (375668425003272420184206635021899839625603889321443608224183265750016689087351639486570864466699270997785385682649) (886018486262691403983808663599786486944425998144654599355978114712604877690753984862234223095669557465318205183665473898201) := rfl
  have hBridge3 : q11EdgeS000G029082P03LogY = N3.frac (-227761581323) (1971261674229) := rfl
  have hInt4 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227761581323 : Int) * (-227761581323 : Int) * (3885872588284120122744441 : Int) = (51875337926753542430329 : Int) * 1971261674229 * 1971261674229 := rfl
  have hBridge8 : (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) = N3.frac (51875337926753542430329) (3885872588284120122744441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P03LogY ^ 2) = (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) := pow_two q11EdgeS000G029082P03LogY
  have hBridge10 : (q11EdgeS000G029082P03LogY ^ 2) = N3.frac (51875337926753542430329) (3885872588284120122744441) := hBridge9.trans hBridge8
  have hInt11 : (886018486262691403983808663599786486944425998144654599355978114712604877690753984862234223095669557465318205183665473898201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3442954948481182774914715775399438967269903666768342540305744282791317230274232647309981312166965562763914133834860730637691785250465792754772650641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (375668425003272420184206635021899839625603889321443608224183265750016689087351639486570864466699270997785385682649 : Int) * (51875337926753542430329 : Int) * (3442954948481182774914715775399438967269903666768342540305744282791317230274232647309981312166965562763914133834860730637691785250465792754772650641 : Int) = (19487926495456026550866415929256065332720536571660082906995815023372351576490402473623181660548903707796487117068102854150035928186661521 : Int) * 886018486262691403983808663599786486944425998144654599355978114712604877690753984862234223095669557465318205183665473898201 * 3885872588284120122744441 := rfl
  have hBridge15 : (q11EdgeS000G029082P03LogP5 * (q11EdgeS000G029082P03LogY ^ 2)) = N3.frac (19487926495456026550866415929256065332720536571660082906995815023372351576490402473623181660548903707796487117068102854150035928186661521) (3442954948481182774914715775399438967269903666768342540305744282791317230274232647309981312166965562763914133834860730637691785250465792754772650641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3442954948481182774914715775399438967269903666768342540305744282791317230274232647309981312166965562763914133834860730637691785250465792754772650641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3442954948481182774914715775399438967269903666768342540305744282791317230274232647309981312166965562763914133834860730637691785250465792754772650641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19487926495456026550866415929256065332720536571660082906995815023372351576490402473623181660548903707796487117068102854150035928186661521 : Int) * 3442954948481182774914715775399438967269903666768342540305744282791317230274232647309981312166965562763914133834860730637691785250465792754772650641 = (19487926495456026550866415929256065332720536571660082906995815023372351576490402473623181660548903707796487117068102854150035928186661521 : Int) * 3442954948481182774914715775399438967269903666768342540305744282791317230274232647309981312166965562763914133834860730637691785250465792754772650641 := rfl
  have hBridge19 : (q11EdgeS000G029082P03LogP5 * (q11EdgeS000G029082P03LogY ^ 2)) = q11EdgeS000G029082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P03LogY ^ 2) 5 q11EdgeS000G029082P03LogP5 q11EdgeS000G029082P03LogP6 q11EdgeS000G029082P03LogP5_exact hBridge19
def q11EdgeS000G029082P03LogPositive : QI := ⟨((158628702325 : Rat) / 137438953472), ((1269029618605 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082P03LogPositive_exact : logPos q11EdgeS000G029082P03LogArgument q11EdgeS000G029082P03LogK = q11EdgeS000G029082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G029082P03LogArgument q11EdgeS000G029082P03LogK q11EdgeS000G029082P03LogDown q11EdgeS000G029082P03LogUp q11EdgeS000G029082P03LogY q11EdgeS000G029082P03LogH0 q11EdgeS000G029082P03LogP6 q11EdgeS000G029082P03LogPositive
    q11EdgeS000G029082P03LogDown_exact q11EdgeS000G029082P03LogUp_exact q11EdgeS000G029082P03LogY_exact q11EdgeS000G029082P03LogH0_exact q11EdgeS000G029082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P03LogDown = N3.frac (871750046453) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G029082P03LogUp = N3.frac (435875023227) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G029082P03LogY = N3.frac (-227761581323) (1971261674229) := rfl
  have hBridge7 : q11EdgeS000G029082P03LogH0 = N3.frac (114215777646175233676975775994153599312406628429472078333375471427084429042017807352245404790971205559732965896189482162568804) (113705705737045396844588778495305932491201336428564006917350524721450959303646761390653391963944259874715836331903735816935795) := rfl
  have hBridge8 : q11EdgeS000G029082P03LogP6 = N3.frac (19487926495456026550866415929256065332720536571660082906995815023372351576490402473623181660548903707796487117068102854150035928186661521) (3442954948481182774914715775399438967269903666768342540305744282791317230274232647309981312166965562763914133834860730637691785250465792754772650641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (871750046453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 871750046452 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G029082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971261674229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971261674228 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227761581323 : Int) * 1 < (0 : Int) * 1971261674229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227761581322 rfl
  have hBridge16 : q11EdgeS000G029082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G029082P03LogY) = N3.frac (227761581323) (1971261674229) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227761581323) (1971261674229))
  have hInt18 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (113705705737045396844588778495305932491201336428564006917350524721450959303646761390653391963944259874715836331903735816935795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (224143699860598119411641789215682803900161595259693371734185132591259071907024858844153081755082536123066605313248504393352568304299127055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227761581323 : Int) * (114215777646175233676975775994153599312406628429472078333375471427084429042017807352245404790971205559732965896189482162568804 : Int) * (224143699860598119411641789215682803900161595259693371734185132591259071907024858844153081755082536123066605313248504393352568304299127055 : Int) = (-26013966128729026005027046516793446182345859183883448539284923740533353050040561813272589069951842051244469646128946317387172558828847692 : Int) * 1971261674229 * 113705705737045396844588778495305932491201336428564006917350524721450959303646761390653391963944259874715836331903735816935795 := rfl
  have hBridge22 : (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogH0) = N3.frac (-26013966128729026005027046516793446182345859183883448539284923740533353050040561813272589069951842051244469646128946317387172558828847692) (224143699860598119411641789215682803900161595259693371734185132591259071907024858844153081755082536123066605313248504393352568304299127055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (224143699860598119411641789215682803900161595259693371734185132591259071907024858844153081755082536123066605313248504393352568304299127055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (224143699860598119411641789215682803900161595259693371734185132591259071907024858844153081755082536123066605313248504393352568304299127055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-26013966128729026005027046516793446182345859183883448539284923740533353050040561813272589069951842051244469646128946317387172558828847692 : Int) * (224143699860598119411641789215682803900161595259693371734185132591259071907024858844153081755082536123066605313248504393352568304299127055 : Int) = (-52027932257458052010054093033586892364691718367766897078569847481066706100081123626545178139903684102488939292257892634774345117657695384 : Int) * 1 * 224143699860598119411641789215682803900161595259693371734185132591259071907024858844153081755082536123066605313248504393352568304299127055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogH0)) = N3.frac (-52027932257458052010054093033586892364691718367766897078569847481066706100081123626545178139903684102488939292257892634774345117657695384) (224143699860598119411641789215682803900161595259693371734185132591259071907024858844153081755082536123066605313248504393352568304299127055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3442954948481182774914715775399438967269903666768342540305744282791317230274232647309981312166965562763914133834860730637691785250465792754772650641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6786965136038036797580538682103575989847773035477309025898464388441156836774638973134524634564954823240580556128503940081902503404913126727866873332837770030789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227761581323 : Int) * (19487926495456026550866415929256065332720536571660082906995815023372351576490402473623181660548903707796487117068102854150035928186661521 : Int) * (6786965136038036797580538682103575989847773035477309025898464388441156836774638973134524634564954823240580556128503940081902503404913126727866873332837770030789 : Int) = (4438600955311454181235608387780797939169429543198353590134649569066486999298566057925126652237111312661785829647828529544821816101058095939116372283 : Int) * 1971261674229 * 3442954948481182774914715775399438967269903666768342540305744282791317230274232647309981312166965562763914133834860730637691785250465792754772650641 := rfl
  have hBridge32 : ((-q11EdgeS000G029082P03LogY) * q11EdgeS000G029082P03LogP6) = N3.frac (4438600955311454181235608387780797939169429543198353590134649569066486999298566057925126652237111312661785829647828529544821816101058095939116372283) (6786965136038036797580538682103575989847773035477309025898464388441156836774638973134524634564954823240580556128503940081902503404913126727866873332837770030789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971261674229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227761581323 : Int) * (-227761581323 : Int) * (3885872588284120122744441 : Int) = (51875337926753542430329 : Int) * 1971261674229 * 1971261674229 := rfl
  have hBridge37 : (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) = N3.frac (51875337926753542430329) (3885872588284120122744441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G029082P03LogY ^ 2) = (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogY) := pow_two q11EdgeS000G029082P03LogY
  have hBridge39 : (q11EdgeS000G029082P03LogY ^ 2) = N3.frac (51875337926753542430329) (3885872588284120122744441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3885872588284120122744441 - (51875337926753542430329 : Int) * 1) * (3885872588284120122744441 : Int) = (3833997250357366580314112 : Int) * 1 * 3885872588284120122744441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G029082P03LogY ^ 2)) = N3.frac (3833997250357366580314112) (3885872588284120122744441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6786965136038036797580538682103575989847773035477309025898464388441156836774638973134524634564954823240580556128503940081902503404913126727866873332837770030789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3885872588284120122744441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6696361004808779537902916028913166975900477162103938109475963016581557428822639355428682197945366877688767917190462949483798514746305292888824459879201267253248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3833997250357366580314112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4438600955311454181235608387780797939169429543198353590134649569066486999298566057925126652237111312661785829647828529544821816101058095939116372283 : Int) * 3885872588284120122744441 * (6696361004808779537902916028913166975900477162103938109475963016581557428822639355428682197945366877688767917190462949483798514746305292888824459879201267253248 : Int) = (4438600955311454181235608387780797939169429543198353590134649569066486999298566057925126652237111312661785829647828529544821816101058095939116372283 : Int) * 6786965136038036797580538682103575989847773035477309025898464388441156836774638973134524634564954823240580556128503940081902503404913126727866873332837770030789 * (3833997250357366580314112 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G029082P03LogY) * q11EdgeS000G029082P03LogP6) / ((1 : Rat) - (q11EdgeS000G029082P03LogY ^ 2))) = N3.frac (4438600955311454181235608387780797939169429543198353590134649569066486999298566057925126652237111312661785829647828529544821816101058095939116372283) (6696361004808779537902916028913166975900477162103938109475963016581557428822639355428682197945366877688767917190462949483798514746305292888824459879201267253248) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6696361004808779537902916028913166975900477162103938109475963016581557428822639355428682197945366877688767917190462949483798514746305292888824459879201267253248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3348180502404389768951458014456583487950238581051969054737981508290778714411319677714341098972683438844383958595231474741899257373152646444412229939600633626624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4438600955311454181235608387780797939169429543198353590134649569066486999298566057925126652237111312661785829647828529544821816101058095939116372283 : Int) * (3348180502404389768951458014456583487950238581051969054737981508290778714411319677714341098972683438844383958595231474741899257373152646444412229939600633626624 : Int) = (4438600955311454181235608387780797939169429543198353590134649569066486999298566057925126652237111312661785829647828529544821816101058095939116372283 : Int) * 1 * 6696361004808779537902916028913166975900477162103938109475963016581557428822639355428682197945366877688767917190462949483798514746305292888824459879201267253248 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G029082P03LogY) * q11EdgeS000G029082P03LogP6) / ((1 : Rat) - (q11EdgeS000G029082P03LogY ^ 2)))) = N3.frac (4438600955311454181235608387780797939169429543198353590134649569066486999298566057925126652237111312661785829647828529544821816101058095939116372283) (3348180502404389768951458014456583487950238581051969054737981508290778714411319677714341098972683438844383958595231474741899257373152646444412229939600633626624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G029082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G029082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G029082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G029082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((435875023227 : Int) * 1099511627776 - (871750046453 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G029082P03LogUp - q11EdgeS000G029082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871750046453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (871750046453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (871750046453 : Int) = (1 : Int) * 1099511627776 * (871750046453 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G029082P03LogUp - q11EdgeS000G029082P03LogDown) / q11EdgeS000G029082P03LogDown) = N3.frac (1) (871750046453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (224143699860598119411641789215682803900161595259693371734185132591259071907024858844153081755082536123066605313248504393352568304299127055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3348180502404389768951458014456583487950238581051969054737981508290778714411319677714341098972683438844383958595231474741899257373152646444412229939600633626624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (117186317584153641913301030505980422078258350336818916915829352790177255004396188720001938464043920359553438550833101615966474008060342625554428047886022176931840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-52027932257458052010054093033586892364691718367766897078569847481066706100081123626545178139903684102488939292257892634774345117657695384 : Int) * 3348180502404389768951458014456583487950238581051969054737981508290778714411319677714341098972683438844383958595231474741899257373152646444412229939600633626624 - (4438600955311454181235608387780797939169429543198353590134649569066486999298566057925126652237111312661785829647828529544821816101058095939116372283 : Int) * 224143699860598119411641789215682803900161595259693371734185132591259071907024858844153081755082536123066605313248504393352568304299127055) * (117186317584153641913301030505980422078258350336818916915829352790177255004396188720001938464043920359553438550833101615966474008060342625554428047886022176931840 : Int) = (-27201129438819920255513140865374990398709272852592313232485566802215486123305064527326567182295811643611136829796159012586254383013624013744213574765990991092497 : Int) * 224143699860598119411641789215682803900161595259693371734185132591259071907024858844153081755082536123066605313248504393352568304299127055 * 3348180502404389768951458014456583487950238581051969054737981508290778714411319677714341098972683438844383958595231474741899257373152646444412229939600633626624 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P03LogY) * q11EdgeS000G029082P03LogP6) / ((1 : Rat) - (q11EdgeS000G029082P03LogY ^ 2))))) = N3.frac (-27201129438819920255513140865374990398709272852592313232485566802215486123305064527326567182295811643611136829796159012586254383013624013744213574765990991092497) (117186317584153641913301030505980422078258350336818916915829352790177255004396188720001938464043920359553438550833101615966474008060342625554428047886022176931840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G029082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (117186317584153641913301030505980422078258350336818916915829352790177255004396188720001938464043920359553438550833101615966474008060342625554428047886022176931840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11175758131423343840913870859716455657792887719804660502989707259195065975608462211609071585087196384387344222148237382504126931005510580592577748097040384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-27201129438819920255513140865374990398709272852592313232485566802215486123305064527326567182295811643611136829796159012586254383013624013744213574765990991092497 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 117186317584153641913301030505980422078258350336818916915829352790177255004396188720001938464043920359553438550833101615966474008060342625554428047886022176931840) * (11175758131423343840913870859716455657792887719804660502989707259195065975608462211609071585087196384387344222148237382504126931005510580592577748097040384000000000000000000000 : Int) = (12898788626527496015601269209067835409915169130454360195623909844696356818781324173367730186045585552530736978668790353919985658493358945809665232466738533450988660587811101631 : Int) * 117186317584153641913301030505980422078258350336818916915829352790177255004396188720001938464043920359553438550833101615966474008060342625554428047886022176931840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P03LogY) * q11EdgeS000G029082P03LogP6) / ((1 : Rat) - (q11EdgeS000G029082P03LogY ^ 2))))) + ((q11EdgeS000G029082P03LogK : Rat) * L2.lo)) = N3.frac (12898788626527496015601269209067835409915169130454360195623909844696356818781324173367730186045585552530736978668790353919985658493358945809665232466738533450988660587811101631) (11175758131423343840913870859716455657792887719804660502989707259195065975608462211609071585087196384387344222148237382504126931005510580592577748097040384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (224143699860598119411641789215682803900161595259693371734185132591259071907024858844153081755082536123066605313248504393352568304299127055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3348180502404389768951458014456583487950238581051969054737981508290778714411319677714341098972683438844383958595231474741899257373152646444412229939600633626624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (117186317584153641913301030505980422078258350336818916915829352790177255004396188720001938464043920359553438550833101615966474008060342625554428047886022176931840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-52027932257458052010054093033586892364691718367766897078569847481066706100081123626545178139903684102488939292257892634774345117657695384 : Int) * 3348180502404389768951458014456583487950238581051969054737981508290778714411319677714341098972683438844383958595231474741899257373152646444412229939600633626624 + (4438600955311454181235608387780797939169429543198353590134649569066486999298566057925126652237111312661785829647828529544821816101058095939116372283 : Int) * 224143699860598119411641789215682803900161595259693371734185132591259071907024858844153081755082536123066605313248504393352568304299127055) * (117186317584153641913301030505980422078258350336818916915829352790177255004396188720001938464043920359553438550833101615966474008060342625554428047886022176931840 : Int) = (-27201129438509218188641339072688497811564616996850453164461682050906060653470410437375667558241052777954539037909834004510906385945486486617139508050252845032687 : Int) * 224143699860598119411641789215682803900161595259693371734185132591259071907024858844153081755082536123066605313248504393352568304299127055 * 3348180502404389768951458014456583487950238581051969054737981508290778714411319677714341098972683438844383958595231474741899257373152646444412229939600633626624 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P03LogY) * q11EdgeS000G029082P03LogP6) / ((1 : Rat) - (q11EdgeS000G029082P03LogY ^ 2))))) = N3.frac (-27201129438509218188641339072688497811564616996850453164461682050906060653470410437375667558241052777954539037909834004510906385945486486617139508050252845032687) (117186317584153641913301030505980422078258350336818916915829352790177255004396188720001938464043920359553438550833101615966474008060342625554428047886022176931840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (117186317584153641913301030505980422078258350336818916915829352790177255004396188720001938464043920359553438550833101615966474008060342625554428047886022176931840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871750046453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (117186317584153641913301030505980422078258350336818916915829352790177255004396188720001938464043920359553438550833101615966474008060342625554428047886022176931840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-27201129438509218188641339072688497811564616996850453164461682050906060653470410437375667558241052777954539037909834004510906385945486486617139508050252845032687 : Int) * 871750046453 + (1 : Int) * 117186317584153641913301030505980422078258350336818916915829352790177255004396188720001938464043920359553438550833101615966474008060342625554428047886022176931840) * (117186317584153641913301030505980422078258350336818916915829352790177255004396188720001938464043920359553438550833101615966474008060342625554428047886022176931840 : Int) = (-27201129438374791677210723751292538527710893097543057631556176772034374237222944809545583957289944749870543979953159486255177444066977812197068513166402540807407 : Int) * 117186317584153641913301030505980422078258350336818916915829352790177255004396188720001938464043920359553438550833101615966474008060342625554428047886022176931840 * 871750046453 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P03LogY) * q11EdgeS000G029082P03LogP6) / ((1 : Rat) - (q11EdgeS000G029082P03LogY ^ 2))))) + ((q11EdgeS000G029082P03LogUp - q11EdgeS000G029082P03LogDown) / q11EdgeS000G029082P03LogDown)) = N3.frac (-27201129438374791677210723751292538527710893097543057631556176772034374237222944809545583957289944749870543979953159486255177444066977812197068513166402540807407) (117186317584153641913301030505980422078258350336818916915829352790177255004396188720001938464043920359553438550833101615966474008060342625554428047886022176931840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G029082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (117186317584153641913301030505980422078258350336818916915829352790177255004396188720001938464043920359553438550833101615966474008060342625554428047886022176931840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11175758131423343840913870859716455657792887719804660502989707259195065975608462211609071585087196384387344222148237382504126931005510580592577748097040384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-27201129438374791677210723751292538527710893097543057631556176772034374237222944809545583957289944749870543979953159486255177444066977812197068513166402540807407 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 117186317584153641913301030505980422078258350336818916915829352790177255004396188720001938464043920359553438550833101615966474008060342625554428047886022176931840) * (11175758131423343840913870859716455657792887719804660502989707259195065975608462211609071585087196384387344222148237382504126931005510580592577748097040384000000000000000000000 : Int) = (12898788626569946784886165082066145418424326484433586922640922129056741733171294802426695653023149341057328921148027659279843581624187078894828159103978860860370417951680963649 : Int) * 117186317584153641913301030505980422078258350336818916915829352790177255004396188720001938464043920359553438550833101615966474008060342625554428047886022176931840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P03LogY) * q11EdgeS000G029082P03LogP6) / ((1 : Rat) - (q11EdgeS000G029082P03LogY ^ 2))))) + ((q11EdgeS000G029082P03LogUp - q11EdgeS000G029082P03LogDown) / q11EdgeS000G029082P03LogDown)) + ((q11EdgeS000G029082P03LogK : Rat) * L2.hi)) = N3.frac (12898788626569946784886165082066145418424326484433586922640922129056741733171294802426695653023149341057328921148027659279843581624187078894828159103978860860370417951680963649) (11175758131423343840913870859716455657792887719804660502989707259195065975608462211609071585087196384387344222148237382504126931005510580592577748097040384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11175758131423343840913870859716455657792887719804660502989707259195065975608462211609071585087196384387344222148237382504126931005510580592577748097040384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269029618600 : Int) * 11175758131423343840913870859716455657792887719804660502989707259195065975608462211609071585087196384387344222148237382504126931005510580592577748097040384000000000000000000000 ≤ (12898788626527496015601269209067835409915169130454360195623909844696356818781324173367730186045585552530736978668790353919985658493358945809665232466738533450988660587811101631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5787768963517186878135943607959399843888088555554542385596728246927087117518038766050815979768538789346513425976061648696727605372892364703094396162026519422161339104578502656 rfl
  have hInt115 : (12898788626527496015601269209067835409915169130454360195623909844696356818781324173367730186045585552530736978668790353919985658493358945809665232466738533450988660587811101631 : Int) * 1099511627776 < ((1269029618600 : Int)+1) * 11175758131423343840913870859716455657792887719804660502989707259195065975608462211609071585087196384387344222148237382504126931005510580592577748097040384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5387989167906156962777927251757055813904799164250118117392979012267978858090423445558255605318657595040830796172175733807399325632618215889483351935013864577838660895421497343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P03LogY) * q11EdgeS000G029082P03LogP6) / ((1 : Rat) - (q11EdgeS000G029082P03LogY ^ 2))))) + ((q11EdgeS000G029082P03LogK : Rat) * L2.lo))) = N3.frac (1269029618600) 1099511627776 := root129_rdn_cert (1269029618600 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11175758131423343840913870859716455657792887719804660502989707259195065975608462211609071585087196384387344222148237382504126931005510580592577748097040384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269029618605 : Int)-1) * 11175758131423343840913870859716455657792887719804660502989707259195065975608462211609071585087196384387344222148237382504126931005510580592577748097040384000000000000000000000 < (12898788626569946784886165082066145418424326484433586922640922129056741733171294802426695653023149341057328921148027659279843581624187078894828159103978860860370417951680963649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7759850874603096325516863322069590488537147188575873994912903440977835620537997602687665633166292588869107236584466628347742696713500343412965654174390156370188057144274714623 rfl
  have hInt119 : (12898788626569946784886165082066145418424326484433586922640922129056741733171294802426695653023149341057328921148027659279843581624187078894828159103978860860370417951680963649 : Int) * 1099511627776 ≤ (1269029618605 : Int) * 11175758131423343840913870859716455657792887719804660502989707259195065975608462211609071585087196384387344222148237382504126931005510580592577748097040384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3415907256820247515397007537646865169255740531228786508076803818217230355070464608921405951920903795518236985563770754156384234292010237179612093922650227629811942855725285376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P03LogY) * q11EdgeS000G029082P03LogP6) / ((1 : Rat) - (q11EdgeS000G029082P03LogY ^ 2))))) + ((q11EdgeS000G029082P03LogUp - q11EdgeS000G029082P03LogDown) / q11EdgeS000G029082P03LogDown)) + ((q11EdgeS000G029082P03LogK : Rat) * L2.hi))) = N3.frac (1269029618605) 1099511627776 := root129_rup_cert (1269029618605 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G029082P03LogPositive.lo = N3.frac (158628702325) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G029082P03LogPositive.hi = N3.frac (1269029618605) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269029618600 : Int) * 137438953472 = (158628702325 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P03LogY) * q11EdgeS000G029082P03LogP6) / ((1 : Rat) - (q11EdgeS000G029082P03LogY ^ 2))))) + ((q11EdgeS000G029082P03LogK : Rat) * L2.lo))) = q11EdgeS000G029082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269029618605 : Int) * 1099511627776 = (1269029618605 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G029082P03LogY * q11EdgeS000G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P03LogY) * q11EdgeS000G029082P03LogP6) / ((1 : Rat) - (q11EdgeS000G029082P03LogY ^ 2))))) + ((q11EdgeS000G029082P03LogUp - q11EdgeS000G029082P03LogDown) / q11EdgeS000G029082P03LogDown)) + ((q11EdgeS000G029082P03LogK : Rat) * L2.hi))) = q11EdgeS000G029082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G029082P03LogValue : QI := ⟨((158628702325 : Rat) / 137438953472), ((1269029618605 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082P03LogValue_exact : logI q11EdgeS000G029082P03LogArgument = q11EdgeS000G029082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G029082P03LogArgument q11EdgeS000G029082P03LogK q11EdgeS000G029082P03LogPositive q11EdgeS000G029082P03LogValue q11EdgeS000G029082P03LogK_exact q11EdgeS000G029082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P03LogArgument = N3.frac (4960402049971002108647866614205521206085841) (1564100786278865555793790730201922001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564100786278865555793790730201922001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564100786278865555793790730201922001562499 rfl
  have hInt7 : (0 : Int) * 1564100786278865555793790730201922001562500 < (4960402049971002108647866614205521206085841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4960402049971002108647866614205521206085840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G029082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082P03LogPositive.lo = N3.frac (158628702325) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G029082P03LogPositive.hi = N3.frac (1269029618605) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G029082P03LogValue.lo = N3.frac (158628702325) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G029082P03LogValue.hi = N3.frac (1269029618605) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (158628702325 : Int) * 137438953472 = (158628702325 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G029082P03LogPositive.lo = q11EdgeS000G029082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1269029618605 : Int) * 1099511627776 = (1269029618605 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G029082P03LogPositive.hi = q11EdgeS000G029082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G029082P03AtanMagnitude : Rat := ((2226253755259195692471 : Rat) / 64778601137500000000)
def q11EdgeS000G029082P03AtanReduced : Rat := ((64778601137500000000 : Rat) / 2226253755259195692471)
def q11EdgeS000G029082P03AtanRatio : Rat := ((64778601137500000000 : Rat) / 2226253755259195692471)
def q11EdgeS000G029082P03AtanDown : Rat := ((3999141215 : Rat) / 137438953472)
def q11EdgeS000G029082P03AtanUp : Rat := ((31993129721 : Rat) / 1099511627776)
def q11EdgeS000G029082P03AtanIndex : Nat := 0
theorem q11EdgeS000G029082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G029082P03AtanArgument = q11EdgeS000G029082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G029082P03AtanArgument = N3.frac (2226253755259195692471) (64778601137500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (64778601137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64778601137499999999 rfl
  have hInt5 : (0 : Int) * 64778601137500000000 ≤ (2226253755259195692471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226253755259195692471 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G029082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G029082P03AtanMagnitude = N3.frac (2226253755259195692471) (64778601137500000000) := rfl
  have hInt8 : (64778601137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64778601137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226253755259195692471 : Int) * 64778601137500000000 = (2226253755259195692471 : Int) * 64778601137500000000 := rfl
  have hBridge11 : q11EdgeS000G029082P03AtanArgument = q11EdgeS000G029082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G029082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G029082P03AtanMagnitude = q11EdgeS000G029082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G029082P03AtanMagnitude = N3.frac (2226253755259195692471) (64778601137500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (64778601137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64778601137499999999 rfl
  have hInt5 : (1 : Int) * 64778601137500000000 < (2226253755259195692471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2161475154121695692470 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G029082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (64778601137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2226253755259195692471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226253755259195692471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 64778601137500000000 * (2226253755259195692471 : Int) = (64778601137500000000 : Int) * 1 * (2226253755259195692471 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G029082P03AtanMagnitude) = N3.frac (64778601137500000000) (2226253755259195692471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G029082P03AtanReduced = N3.frac (64778601137500000000) (2226253755259195692471) := rfl
  have hInt14 : (2226253755259195692471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2226253755259195692471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (64778601137500000000 : Int) * 2226253755259195692471 = (64778601137500000000 : Int) * 2226253755259195692471 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G029082P03AtanMagnitude) = q11EdgeS000G029082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G029082P03AtanIndex_exact : atIdx q11EdgeS000G029082P03AtanReduced = q11EdgeS000G029082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G029082P03AtanReduced = N3.frac (64778601137500000000) (2226253755259195692471) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2226253755259195692471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2226253755259195692470 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (64778601137500000000 : Int) * 8 < (1 : Int) * 2226253755259195692471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1708024946159195692470 rfl
  have hBridge13 : q11EdgeS000G029082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G029082P03AtanIndex]
theorem q11EdgeS000G029082P03AtanRatio_exact : (q11EdgeS000G029082P03AtanReduced - (q11EdgeS000G029082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G029082P03AtanReduced * ((q11EdgeS000G029082P03AtanIndex : Rat) / 4)) = q11EdgeS000G029082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G029082P03AtanReduced = N3.frac (64778601137500000000) (2226253755259195692471) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G029082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G029082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G029082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G029082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2226253755259195692471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2226253755259195692471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((64778601137500000000 : Int) * 1 - (0 : Int) * 2226253755259195692471) * (2226253755259195692471 : Int) = (64778601137500000000 : Int) * 2226253755259195692471 * 1 := rfl
  have hBridge16 : (q11EdgeS000G029082P03AtanReduced - ((q11EdgeS000G029082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (64778601137500000000) (2226253755259195692471) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2226253755259195692471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64778601137500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2226253755259195692471 * 1 := rfl
  have hBridge22 : (q11EdgeS000G029082P03AtanReduced * ((q11EdgeS000G029082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G029082P03AtanReduced * ((q11EdgeS000G029082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2226253755259195692471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2226253755259195692471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (64778601137500000000 : Int) * 1 * (2226253755259195692471 : Int) = (64778601137500000000 : Int) * 2226253755259195692471 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082P03AtanReduced - ((q11EdgeS000G029082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082P03AtanReduced * ((q11EdgeS000G029082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (64778601137500000000) (2226253755259195692471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G029082P03AtanRatio = N3.frac (64778601137500000000) (2226253755259195692471) := rfl
  have hInt35 : (2226253755259195692471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2226253755259195692471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (64778601137500000000 : Int) * 2226253755259195692471 = (64778601137500000000 : Int) * 2226253755259195692471 := rfl
  have hBridge38 : ((q11EdgeS000G029082P03AtanReduced - ((q11EdgeS000G029082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082P03AtanReduced * ((q11EdgeS000G029082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G029082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G029082P03AtanDown_exact : rdn q11EdgeS000G029082P03AtanRatio = q11EdgeS000G029082P03AtanDown := by
  have hBridge1 : q11EdgeS000G029082P03AtanRatio = N3.frac (64778601137500000000) (2226253755259195692471) := rfl
  have hInt2 : 0 < (2226253755259195692471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (31993129720 : Int) * 2226253755259195692471 ≤ (64778601137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100290183110069661880 rfl
  have hInt4 : (64778601137500000000 : Int) * 1099511627776 < ((31993129720 : Int)+1) * 2226253755259195692471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2125963572149126030590 rfl
  have hBridge5 : (rdn q11EdgeS000G029082P03AtanRatio) = N3.frac (31993129720) 1099511627776 := root129_rdn_cert (31993129720 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082P03AtanDown = N3.frac (3999141215) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31993129720 : Int) * 137438953472 = (3999141215 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G029082P03AtanRatio) = q11EdgeS000G029082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G029082P03AtanUp_exact : rup q11EdgeS000G029082P03AtanRatio = q11EdgeS000G029082P03AtanUp := by
  have hBridge1 : q11EdgeS000G029082P03AtanRatio = N3.frac (64778601137500000000) (2226253755259195692471) := rfl
  have hInt2 : 0 < (2226253755259195692471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((31993129721 : Int)-1) * 2226253755259195692471 < (64778601137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100290183110069661879 rfl
  have hInt4 : (64778601137500000000 : Int) * 1099511627776 ≤ (31993129721 : Int) * 2226253755259195692471 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2125963572149126030591 rfl
  have hBridge5 : (rup q11EdgeS000G029082P03AtanRatio) = N3.frac (31993129721) 1099511627776 := root129_rup_cert (31993129721 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082P03AtanUp = N3.frac (31993129721) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31993129721 : Int) * 1099511627776 = (31993129721 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G029082P03AtanRatio) = q11EdgeS000G029082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G029082P03AtanH0 : Rat := ((1666130855615453914204093560985914962349744080174060213696407214881885131537747135559642397025149723385667848633857 : Rat) / (693 * 2 ^ 370))
def q11EdgeS000G029082P03AtanH1 : Rat := ((29394775760495527712963369541924513823515699618134864060544606590901876280376833106244844351 : Rat) / (693 * 2 ^ 296))
def q11EdgeS000G029082P03AtanH2 : Rat := ((4667987881822809373514421349303848126879903040480623289974616740497797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G029082P03AtanH3 : Rat := ((35301134678272038245614623289007399378404867519 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G029082P03AtanH4 : Rat := ((207640187072146784316599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G029082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082P03AtanP1 : Rat := ((15993130457511676225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G029082P03AtanP2 : Rat := ((255780221830987638085602382209230250625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G029082P03AtanP3 : Rat := ((4090726456194261359393482974779502521576256880420603890625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G029082P03AtanP4 : Rat := ((65423521879909245126147243130294850295266479619928687223691275276600312890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G029082P03AtanP5 : Rat := ((1046326920415258105324581147062449259806548230276673359466208252039191645805751076199318837890625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G029082P03AtanP6 : Rat := ((16734042939407660100536627313585587419064296306189173070667923388122465721663175975901277702881755132808886962890625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G029082P03AtanH6_exact : hsum (-q11EdgeS000G029082P03AtanDown ^ 2) 6 0 = q11EdgeS000G029082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G029082P03AtanDown = N3.frac (3999141215) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3999141215 : Int) * (3999141215 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15993130457511676225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P03AtanDown ^ 2) = (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) := pow_two q11EdgeS000G029082P03AtanDown
  have hBridge8 : (q11EdgeS000G029082P03AtanDown ^ 2) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P03AtanDown ^ 2)) = N3.frac (-15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G029082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G029082P03AtanH5_exact : hsum (-q11EdgeS000G029082P03AtanDown ^ 2) 5 1 = q11EdgeS000G029082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G029082P03AtanDown = N3.frac (3999141215) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3999141215 : Int) * (3999141215 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15993130457511676225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P03AtanDown ^ 2) = (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) := pow_two q11EdgeS000G029082P03AtanDown
  have hBridge8 : (q11EdgeS000G029082P03AtanDown ^ 2) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P03AtanDown ^ 2)) = N3.frac (-15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15993130457511676225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P03AtanDown ^ 2)) * q11EdgeS000G029082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082P03AtanDown ^ 2)) * q11EdgeS000G029082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082P03AtanDown ^ 2)) * q11EdgeS000G029082P03AtanH6)) = q11EdgeS000G029082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P03AtanDown ^ 2) 5 0 q11EdgeS000G029082P03AtanH6 q11EdgeS000G029082P03AtanH5 q11EdgeS000G029082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f66cf3bf1a56e3f5 : q11EdgeS000G029082P03AtanH4 = N3.frac (207640187072146784316599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G029082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P03AtanH4_exact : hsum (-q11EdgeS000G029082P03AtanDown ^ 2) 4 2 = q11EdgeS000G029082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G029082P03AtanDown = N3.frac (3999141215) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3999141215 : Int) * (3999141215 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15993130457511676225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P03AtanDown ^ 2) = (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) := pow_two q11EdgeS000G029082P03AtanDown
  have hBridge8 : (q11EdgeS000G029082P03AtanDown ^ 2) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P03AtanDown ^ 2)) = N3.frac (-15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P03AtanH4 = N3.frac (207640187072146784316599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f66cf3bf1a56e3f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15993130457511676225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-15993130457511676225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P03AtanDown ^ 2)) * q11EdgeS000G029082P03AtanH5) = N3.frac (-15993130457511676225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-15993130457511676225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207640187072146784316599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082P03AtanDown ^ 2)) * q11EdgeS000G029082P03AtanH5)) = N3.frac (207640187072146784316599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207640187072146784316599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207640187072146784316599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082P03AtanDown ^ 2)) * q11EdgeS000G029082P03AtanH5)) = q11EdgeS000G029082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P03AtanDown ^ 2) 4 1 q11EdgeS000G029082P03AtanH5 q11EdgeS000G029082P03AtanH4 q11EdgeS000G029082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_741c461750fcc31a : q11EdgeS000G029082P03AtanH3 = N3.frac (35301134678272038245614623289007399378404867519) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G029082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P03AtanH3_exact : hsum (-q11EdgeS000G029082P03AtanDown ^ 2) 3 3 = q11EdgeS000G029082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G029082P03AtanDown = N3.frac (3999141215) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3999141215 : Int) * (3999141215 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15993130457511676225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P03AtanDown ^ 2) = (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) := pow_two q11EdgeS000G029082P03AtanDown
  have hBridge8 : (q11EdgeS000G029082P03AtanDown ^ 2) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P03AtanDown ^ 2)) = N3.frac (-15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P03AtanH3 = N3.frac (35301134678272038245614623289007399378404867519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_741c461750fcc31a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P03AtanH4 = N3.frac (207640187072146784316599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f66cf3bf1a56e3f5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15993130457511676225 : Int) * (207640187072146784316599 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-3320816600066972939707779266800749581158775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P03AtanDown ^ 2)) * q11EdgeS000G029082P03AtanH4) = N3.frac (-3320816600066972939707779266800749581158775) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-3320816600066972939707779266800749581158775 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35301134678272038245614623289007399378404867519 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082P03AtanDown ^ 2)) * q11EdgeS000G029082P03AtanH4)) = N3.frac (35301134678272038245614623289007399378404867519) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35301134678272038245614623289007399378404867519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35301134678272038245614623289007399378404867519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082P03AtanDown ^ 2)) * q11EdgeS000G029082P03AtanH4)) = q11EdgeS000G029082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P03AtanDown ^ 2) 3 2 q11EdgeS000G029082P03AtanH4 q11EdgeS000G029082P03AtanH3 q11EdgeS000G029082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4fc0a78369da7245 : q11EdgeS000G029082P03AtanH2 = N3.frac (4667987881822809373514421349303848126879903040480623289974616740497797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G029082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P03AtanH2_exact : hsum (-q11EdgeS000G029082P03AtanDown ^ 2) 2 4 = q11EdgeS000G029082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G029082P03AtanDown = N3.frac (3999141215) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3999141215 : Int) * (3999141215 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15993130457511676225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P03AtanDown ^ 2) = (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) := pow_two q11EdgeS000G029082P03AtanDown
  have hBridge8 : (q11EdgeS000G029082P03AtanDown ^ 2) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P03AtanDown ^ 2)) = N3.frac (-15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P03AtanH2 = N3.frac (4667987881822809373514421349303848126879903040480623289974616740497797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4fc0a78369da7245
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P03AtanH3 = N3.frac (35301134678272038245614623289007399378404867519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_741c461750fcc31a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15993130457511676225 : Int) * (35301134678272038245614623289007399378404867519 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-564575652207794182327802904460577465546446144906178475316747035775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P03AtanDown ^ 2)) * q11EdgeS000G029082P03AtanH3) = N3.frac (-564575652207794182327802904460577465546446144906178475316747035775) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-564575652207794182327802904460577465546446144906178475316747035775 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4667987881822809373514421349303848126879903040480623289974616740497797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082P03AtanDown ^ 2)) * q11EdgeS000G029082P03AtanH3)) = N3.frac (4667987881822809373514421349303848126879903040480623289974616740497797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4667987881822809373514421349303848126879903040480623289974616740497797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4667987881822809373514421349303848126879903040480623289974616740497797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082P03AtanDown ^ 2)) * q11EdgeS000G029082P03AtanH3)) = q11EdgeS000G029082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P03AtanDown ^ 2) 2 3 q11EdgeS000G029082P03AtanH3 q11EdgeS000G029082P03AtanH2 q11EdgeS000G029082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ef281ec576037baa : q11EdgeS000G029082P03AtanH1 = N3.frac (29394775760495527712963369541924513823515699618134864060544606590901876280376833106244844351) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G029082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P03AtanH1_exact : hsum (-q11EdgeS000G029082P03AtanDown ^ 2) 1 5 = q11EdgeS000G029082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G029082P03AtanDown = N3.frac (3999141215) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3999141215 : Int) * (3999141215 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15993130457511676225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P03AtanDown ^ 2) = (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) := pow_two q11EdgeS000G029082P03AtanDown
  have hBridge8 : (q11EdgeS000G029082P03AtanDown ^ 2) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P03AtanDown ^ 2)) = N3.frac (-15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P03AtanH1 = N3.frac (29394775760495527712963369541924513823515699618134864060544606590901876280376833106244844351) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ef281ec576037baa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P03AtanH2 = N3.frac (4667987881822809373514421349303848126879903040480623289974616740497797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4fc0a78369da7245
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15993130457511676225 : Int) * (4667987881822809373514421349303848126879903040480623289974616740497797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-14931147833615157537315084485883376664875315417090558014671146652003734956340589277955265 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P03AtanDown ^ 2)) * q11EdgeS000G029082P03AtanH2) = N3.frac (-14931147833615157537315084485883376664875315417090558014671146652003734956340589277955265) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-14931147833615157537315084485883376664875315417090558014671146652003734956340589277955265 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29394775760495527712963369541924513823515699618134864060544606590901876280376833106244844351 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082P03AtanDown ^ 2)) * q11EdgeS000G029082P03AtanH2)) = N3.frac (29394775760495527712963369541924513823515699618134864060544606590901876280376833106244844351) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29394775760495527712963369541924513823515699618134864060544606590901876280376833106244844351 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29394775760495527712963369541924513823515699618134864060544606590901876280376833106244844351 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082P03AtanDown ^ 2)) * q11EdgeS000G029082P03AtanH2)) = q11EdgeS000G029082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P03AtanDown ^ 2) 1 4 q11EdgeS000G029082P03AtanH2 q11EdgeS000G029082P03AtanH1 q11EdgeS000G029082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3f41571ff1b894af : q11EdgeS000G029082P03AtanH0 = N3.frac (1666130855615453914204093560985914962349744080174060213696407214881885131537747135559642397025149723385667848633857) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G029082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P03AtanH0_exact : hsum (-q11EdgeS000G029082P03AtanDown ^ 2) 0 6 = q11EdgeS000G029082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G029082P03AtanDown = N3.frac (3999141215) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3999141215 : Int) * (3999141215 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15993130457511676225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P03AtanDown ^ 2) = (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) := pow_two q11EdgeS000G029082P03AtanDown
  have hBridge8 : (q11EdgeS000G029082P03AtanDown ^ 2) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P03AtanDown ^ 2)) = N3.frac (-15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P03AtanH0 = N3.frac (1666130855615453914204093560985914962349744080174060213696407214881885131537747135559642397025149723385667848633857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3f41571ff1b894af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P03AtanH1 = N3.frac (29394775760495527712963369541924513823515699618134864060544606590901876280376833106244844351) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ef281ec576037baa
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15993130457511676225 : Int) * (29394775760495527712963369541924513823515699618134864060544606590901876280376833106244844351 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-470114483506906969574333874895851060916278372848632793349091828459423372382683392389250596630460884290232254975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P03AtanDown ^ 2)) * q11EdgeS000G029082P03AtanH1) = N3.frac (-470114483506906969574333874895851060916278372848632793349091828459423372382683392389250596630460884290232254975) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-470114483506906969574333874895851060916278372848632793349091828459423372382683392389250596630460884290232254975 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1666130855615453914204093560985914962349744080174060213696407214881885131537747135559642397025149723385667848633857 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082P03AtanDown ^ 2)) * q11EdgeS000G029082P03AtanH1)) = N3.frac (1666130855615453914204093560985914962349744080174060213696407214881885131537747135559642397025149723385667848633857) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1666130855615453914204093560985914962349744080174060213696407214881885131537747135559642397025149723385667848633857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1666130855615453914204093560985914962349744080174060213696407214881885131537747135559642397025149723385667848633857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082P03AtanDown ^ 2)) * q11EdgeS000G029082P03AtanH1)) = q11EdgeS000G029082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P03AtanDown ^ 2) 0 5 q11EdgeS000G029082P03AtanH1 q11EdgeS000G029082P03AtanH0 q11EdgeS000G029082P03AtanH1_exact hBridge33
theorem q11EdgeS000G029082P03AtanP0_exact : (q11EdgeS000G029082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G029082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G029082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_53d66c582dfc25b9 : q11EdgeS000G029082P03AtanP1 = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G029082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P03AtanP1_exact : (q11EdgeS000G029082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G029082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G029082P03AtanP1 = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_53d66c582dfc25b9
  have hBridge2 : q11EdgeS000G029082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082P03AtanDown = N3.frac (3999141215) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3999141215 : Int) * (3999141215 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15993130457511676225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P03AtanDown ^ 2) = (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) := pow_two q11EdgeS000G029082P03AtanDown
  have hBridge10 : (q11EdgeS000G029082P03AtanDown ^ 2) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15993130457511676225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15993130457511676225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P03AtanP0 * (q11EdgeS000G029082P03AtanDown ^ 2)) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15993130457511676225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (15993130457511676225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P03AtanP0 * (q11EdgeS000G029082P03AtanDown ^ 2)) = q11EdgeS000G029082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P03AtanDown ^ 2) 0 q11EdgeS000G029082P03AtanP0 q11EdgeS000G029082P03AtanP1 q11EdgeS000G029082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_06557646e0cb9343 : q11EdgeS000G029082P03AtanP2 = N3.frac (255780221830987638085602382209230250625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G029082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P03AtanP2_exact : (q11EdgeS000G029082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G029082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G029082P03AtanP2 = N3.frac (255780221830987638085602382209230250625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_06557646e0cb9343
  have hBridge2 : q11EdgeS000G029082P03AtanP1 = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_53d66c582dfc25b9
  have hBridge3 : q11EdgeS000G029082P03AtanDown = N3.frac (3999141215) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3999141215 : Int) * (3999141215 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15993130457511676225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P03AtanDown ^ 2) = (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) := pow_two q11EdgeS000G029082P03AtanDown
  have hBridge10 : (q11EdgeS000G029082P03AtanDown ^ 2) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15993130457511676225 : Int) * (15993130457511676225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (255780221830987638085602382209230250625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P03AtanP1 * (q11EdgeS000G029082P03AtanDown ^ 2)) = N3.frac (255780221830987638085602382209230250625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255780221830987638085602382209230250625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (255780221830987638085602382209230250625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P03AtanP1 * (q11EdgeS000G029082P03AtanDown ^ 2)) = q11EdgeS000G029082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P03AtanDown ^ 2) 1 q11EdgeS000G029082P03AtanP1 q11EdgeS000G029082P03AtanP2 q11EdgeS000G029082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1e79f5e2be87efcb : q11EdgeS000G029082P03AtanP3 = N3.frac (4090726456194261359393482974779502521576256880420603890625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G029082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P03AtanP3_exact : (q11EdgeS000G029082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G029082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G029082P03AtanP3 = N3.frac (4090726456194261359393482974779502521576256880420603890625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1e79f5e2be87efcb
  have hBridge2 : q11EdgeS000G029082P03AtanP2 = N3.frac (255780221830987638085602382209230250625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_06557646e0cb9343
  have hBridge3 : q11EdgeS000G029082P03AtanDown = N3.frac (3999141215) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3999141215 : Int) * (3999141215 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15993130457511676225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P03AtanDown ^ 2) = (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) := pow_two q11EdgeS000G029082P03AtanDown
  have hBridge10 : (q11EdgeS000G029082P03AtanDown ^ 2) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (255780221830987638085602382209230250625 : Int) * (15993130457511676225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (4090726456194261359393482974779502521576256880420603890625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P03AtanP2 * (q11EdgeS000G029082P03AtanDown ^ 2)) = N3.frac (4090726456194261359393482974779502521576256880420603890625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4090726456194261359393482974779502521576256880420603890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (4090726456194261359393482974779502521576256880420603890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P03AtanP2 * (q11EdgeS000G029082P03AtanDown ^ 2)) = q11EdgeS000G029082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P03AtanDown ^ 2) 2 q11EdgeS000G029082P03AtanP2 q11EdgeS000G029082P03AtanP3 q11EdgeS000G029082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b318c991c58147db : q11EdgeS000G029082P03AtanP4 = N3.frac (65423521879909245126147243130294850295266479619928687223691275276600312890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G029082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P03AtanP4_exact : (q11EdgeS000G029082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G029082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G029082P03AtanP4 = N3.frac (65423521879909245126147243130294850295266479619928687223691275276600312890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b318c991c58147db
  have hBridge2 : q11EdgeS000G029082P03AtanP3 = N3.frac (4090726456194261359393482974779502521576256880420603890625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1e79f5e2be87efcb
  have hBridge3 : q11EdgeS000G029082P03AtanDown = N3.frac (3999141215) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3999141215 : Int) * (3999141215 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15993130457511676225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P03AtanDown ^ 2) = (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) := pow_two q11EdgeS000G029082P03AtanDown
  have hBridge10 : (q11EdgeS000G029082P03AtanDown ^ 2) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4090726456194261359393482974779502521576256880420603890625 : Int) * (15993130457511676225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (65423521879909245126147243130294850295266479619928687223691275276600312890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P03AtanP3 * (q11EdgeS000G029082P03AtanDown ^ 2)) = N3.frac (65423521879909245126147243130294850295266479619928687223691275276600312890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65423521879909245126147243130294850295266479619928687223691275276600312890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (65423521879909245126147243130294850295266479619928687223691275276600312890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P03AtanP3 * (q11EdgeS000G029082P03AtanDown ^ 2)) = q11EdgeS000G029082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P03AtanDown ^ 2) 3 q11EdgeS000G029082P03AtanP3 q11EdgeS000G029082P03AtanP4 q11EdgeS000G029082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9c7d6f7f16318f14 : q11EdgeS000G029082P03AtanP5 = N3.frac (1046326920415258105324581147062449259806548230276673359466208252039191645805751076199318837890625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G029082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P03AtanP5_exact : (q11EdgeS000G029082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G029082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G029082P03AtanP5 = N3.frac (1046326920415258105324581147062449259806548230276673359466208252039191645805751076199318837890625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9c7d6f7f16318f14
  have hBridge2 : q11EdgeS000G029082P03AtanP4 = N3.frac (65423521879909245126147243130294850295266479619928687223691275276600312890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b318c991c58147db
  have hBridge3 : q11EdgeS000G029082P03AtanDown = N3.frac (3999141215) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3999141215 : Int) * (3999141215 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15993130457511676225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P03AtanDown ^ 2) = (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) := pow_two q11EdgeS000G029082P03AtanDown
  have hBridge10 : (q11EdgeS000G029082P03AtanDown ^ 2) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65423521879909245126147243130294850295266479619928687223691275276600312890625 : Int) * (15993130457511676225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1046326920415258105324581147062449259806548230276673359466208252039191645805751076199318837890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P03AtanP4 * (q11EdgeS000G029082P03AtanDown ^ 2)) = N3.frac (1046326920415258105324581147062449259806548230276673359466208252039191645805751076199318837890625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1046326920415258105324581147062449259806548230276673359466208252039191645805751076199318837890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1046326920415258105324581147062449259806548230276673359466208252039191645805751076199318837890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P03AtanP4 * (q11EdgeS000G029082P03AtanDown ^ 2)) = q11EdgeS000G029082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P03AtanDown ^ 2) 4 q11EdgeS000G029082P03AtanP4 q11EdgeS000G029082P03AtanP5 q11EdgeS000G029082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_36fcd795ed2491be : q11EdgeS000G029082P03AtanP6 = N3.frac (16734042939407660100536627313585587419064296306189173070667923388122465721663175975901277702881755132808886962890625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G029082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P03AtanP6_exact : (q11EdgeS000G029082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G029082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G029082P03AtanP6 = N3.frac (16734042939407660100536627313585587419064296306189173070667923388122465721663175975901277702881755132808886962890625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_36fcd795ed2491be
  have hBridge2 : q11EdgeS000G029082P03AtanP5 = N3.frac (1046326920415258105324581147062449259806548230276673359466208252039191645805751076199318837890625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9c7d6f7f16318f14
  have hBridge3 : q11EdgeS000G029082P03AtanDown = N3.frac (3999141215) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3999141215 : Int) * (3999141215 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15993130457511676225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P03AtanDown ^ 2) = (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanDown) := pow_two q11EdgeS000G029082P03AtanDown
  have hBridge10 : (q11EdgeS000G029082P03AtanDown ^ 2) = N3.frac (15993130457511676225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1046326920415258105324581147062449259806548230276673359466208252039191645805751076199318837890625 : Int) * (15993130457511676225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (16734042939407660100536627313585587419064296306189173070667923388122465721663175975901277702881755132808886962890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P03AtanP5 * (q11EdgeS000G029082P03AtanDown ^ 2)) = N3.frac (16734042939407660100536627313585587419064296306189173070667923388122465721663175975901277702881755132808886962890625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16734042939407660100536627313585587419064296306189173070667923388122465721663175975901277702881755132808886962890625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (16734042939407660100536627313585587419064296306189173070667923388122465721663175975901277702881755132808886962890625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P03AtanP5 * (q11EdgeS000G029082P03AtanDown ^ 2)) = q11EdgeS000G029082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P03AtanDown ^ 2) 5 q11EdgeS000G029082P03AtanP5 q11EdgeS000G029082P03AtanP6 q11EdgeS000G029082P03AtanP5_exact hBridge19
def q11EdgeS000G029082P03AtanSeries : QI := ⟨((1636209382340715956358010392679350887897439849529884105039998384044600018391847912934199516491275177136007313844386791276772716917792823618959584085 : Rat) / (9009 * 2 ^ 481)), ((1636209382391872910100600902956806948245754452561347078601004550882227827217921714779483831137641962792304286004379759587304940684579321476457157803 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS000G029082P03AtanShifted : QI := ⟨((1636209382340715956358010392679350887897439849529884105039998384044600018391847912934199516491275177136007313844386791276772716917792823618959584085 : Rat) / (9009 * 2 ^ 481)), ((1636209382391872910100600902956806948245754452561347078601004550882227827217921714779483831137641962792304286004379759587304940684579321476457157803 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS000G029082P03AtanPositive : QI := ⟨((8270017317453589129519080126469157860370068286545459992090400406481838735142987127841280357923148162369198329996841845682129041629710166947181055294460861530200389 : Rat) / (859165191650390625 * 2 ^ 481)), ((8270017317458467836834890219125810673372986787203831853171132501581317939302435298726169393586432413617837946866289836098877186923090334003660364552630711080756923 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G029082P03AtanValue : QI := ⟨((1695124721073 : Rat) / 1099511627776), ((1695124721075 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e08fc6127d877e8d : q11EdgeS000G029082P03AtanSeries.lo = N3.frac (1636209382340715956358010392679350887897439849529884105039998384044600018391847912934199516491275177136007313844386791276772716917792823618959584085) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f80e8baf6ed34397 : q11EdgeS000G029082P03AtanSeries.hi = N3.frac (1636209382391872910100600902956806948245754452561347078601004550882227827217921714779483831137641962792304286004379759587304940684579321476457157803) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P03AtanSeries_exact : atser q11EdgeS000G029082P03AtanRatio = q11EdgeS000G029082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G029082P03AtanRatio q11EdgeS000G029082P03AtanDown q11EdgeS000G029082P03AtanUp q11EdgeS000G029082P03AtanH0 q11EdgeS000G029082P03AtanP6 q11EdgeS000G029082P03AtanSeries
    q11EdgeS000G029082P03AtanDown_exact q11EdgeS000G029082P03AtanUp_exact q11EdgeS000G029082P03AtanH0_exact q11EdgeS000G029082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P03AtanDown = N3.frac (3999141215) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G029082P03AtanUp = N3.frac (31993129721) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G029082P03AtanH0 = N3.frac (1666130855615453914204093560985914962349744080174060213696407214881885131537747135559642397025149723385667848633857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3f41571ff1b894af
  have hBridge7 : q11EdgeS000G029082P03AtanP6 = N3.frac (16734042939407660100536627313585587419064296306189173070667923388122465721663175975901277702881755132808886962890625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_36fcd795ed2491be
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (3999141215 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3999141215 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G029082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (3999141215 : Int) * (1666130855615453914204093560985914962349744080174060213696407214881885131537747135559642397025149723385667848633857 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (6663092574274975939226664481454888560418034795726348574485009590457508186428300898064758000604669650337473633772038973116255 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanH0) = N3.frac (6663092574274975939226664481454888560418034795726348574485009590457508186428300898064758000604669650337473633772038973116255) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3999141215 : Int) * (16734042939407660100536627313585587419064296306189173070667923388122465721663175975901277702881755132808886962890625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (66921800812564921194767069906854852077565504093053381613676199999902994134927925393024646432754951223153818571572073974609375 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanP6) = N3.frac (66921800812564921194767069906854852077565504093053381613676199999902994134927925393024646432754951223153818571572073974609375) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (66921800812564921194767069906854852077565504093053381613676199999902994134927925393024646432754951223153818571572073974609375 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (66921800812564921194767069906854852077565504093053381613676199999902994134927925393024646432754951223153818571572073974609375 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanP6) / (13 : Rat)) = N3.frac (66921800812564921194767069906854852077565504093053381613676199999902994134927925393024646432754951223153818571572073974609375) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((6663092574274975939226664481454888560418034795726348574485009590457508186428300898064758000604669650337473633772038973116255 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (66921800812564921194767069906854852077565504093053381613676199999902994134927925393024646432754951223153818571572073974609375 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1636209382340715956358010392679350887897439849529884105039998384044600018391847912934199516491275177136007313844386791276772716917792823618959584085 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanH0) - ((q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanP6) / (13 : Rat))) = N3.frac (1636209382340715956358010392679350887897439849529884105039998384044600018391847912934199516491275177136007313844386791276772716917792823618959584085) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((6663092574274975939226664481454888560418034795726348574485009590457508186428300898064758000604669650337473633772038973116255 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (66921800812564921194767069906854852077565504093053381613676199999902994134927925393024646432754951223153818571572073974609375 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1636209382340715956450764008605565868673387008420784930019504172717572005308403126134065066362285281730739473800185153672063909457991718147768177835 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanH0) + ((q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanP6) / (13 : Rat))) = N3.frac (1636209382340715956450764008605565868673387008420784930019504172717572005308403126134065066362285281730739473800185153672063909457991718147768177835) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31993129721 : Int) * 137438953472 - (3999141215 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G029082P03AtanUp - q11EdgeS000G029082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1636209382340715956450764008605565868673387008420784930019504172717572005308403126134065066362285281730739473800185153672063909457991718147768177835 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1636209382391872910100600902956806948245754452561347078601004550882227827217921714779483831137641962792304286004379759587304940684579321476457157803 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanH0) + ((q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G029082P03AtanUp - q11EdgeS000G029082P03AtanDown)) = N3.frac (1636209382391872910100600902956806948245754452561347078601004550882227827217921714779483831137641962792304286004379759587304940684579321476457157803) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G029082P03AtanSeries.lo = N3.frac (1636209382340715956358010392679350887897439849529884105039998384044600018391847912934199516491275177136007313844386791276772716917792823618959584085) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e08fc6127d877e8d
  have hBridge52 : q11EdgeS000G029082P03AtanSeries.hi = N3.frac (1636209382391872910100600902956806948245754452561347078601004550882227827217921714779483831137641962792304286004379759587304940684579321476457157803) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f80e8baf6ed34397
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1636209382340715956358010392679350887897439849529884105039998384044600018391847912934199516491275177136007313844386791276772716917792823618959584085 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1636209382340715956358010392679350887897439849529884105039998384044600018391847912934199516491275177136007313844386791276772716917792823618959584085 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanH0) - ((q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanP6) / (13 : Rat))) = q11EdgeS000G029082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1636209382391872910100600902956806948245754452561347078601004550882227827217921714779483831137641962792304286004379759587304940684579321476457157803 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1636209382391872910100600902956806948245754452561347078601004550882227827217921714779483831137641962792304286004379759587304940684579321476457157803 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanH0) + ((q11EdgeS000G029082P03AtanDown * q11EdgeS000G029082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G029082P03AtanUp - q11EdgeS000G029082P03AtanDown)) = q11EdgeS000G029082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d1c3dfb6d3f22ff1 : q11EdgeS000G029082P03AtanShifted.lo = N3.frac (1636209382340715956358010392679350887897439849529884105039998384044600018391847912934199516491275177136007313844386791276772716917792823618959584085) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a2a60d67bad7a01 : q11EdgeS000G029082P03AtanShifted.hi = N3.frac (1636209382391872910100600902956806948245754452561347078601004550882227827217921714779483831137641962792304286004379759587304940684579321476457157803) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P03AtanShifted_exact : atanS q11EdgeS000G029082P03AtanReduced = q11EdgeS000G029082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G029082P03AtanReduced q11EdgeS000G029082P03AtanRatio q11EdgeS000G029082P03AtanIndex q11EdgeS000G029082P03AtanSeries q11EdgeS000G029082P03AtanShifted
    q11EdgeS000G029082P03AtanIndex_exact q11EdgeS000G029082P03AtanRatio_exact q11EdgeS000G029082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P03AtanSeries.lo = N3.frac (1636209382340715956358010392679350887897439849529884105039998384044600018391847912934199516491275177136007313844386791276772716917792823618959584085) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e08fc6127d877e8d
  have hBridge5 : q11EdgeS000G029082P03AtanSeries.hi = N3.frac (1636209382391872910100600902956806948245754452561347078601004550882227827217921714779483831137641962792304286004379759587304940684579321476457157803) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f80e8baf6ed34397
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (1636209382340715956358010392679350887897439849529884105039998384044600018391847912934199516491275177136007313844386791276772716917792823618959584085 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1636209382340715956358010392679350887897439849529884105039998384044600018391847912934199516491275177136007313844386791276772716917792823618959584085 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G029082P03AtanSeries.lo) = N3.frac (1636209382340715956358010392679350887897439849529884105039998384044600018391847912934199516491275177136007313844386791276772716917792823618959584085) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (1636209382391872910100600902956806948245754452561347078601004550882227827217921714779483831137641962792304286004379759587304940684579321476457157803 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1636209382391872910100600902956806948245754452561347078601004550882227827217921714779483831137641962792304286004379759587304940684579321476457157803 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G029082P03AtanSeries.hi) = N3.frac (1636209382391872910100600902956806948245754452561347078601004550882227827217921714779483831137641962792304286004379759587304940684579321476457157803) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G029082P03AtanShifted.lo = N3.frac (1636209382340715956358010392679350887897439849529884105039998384044600018391847912934199516491275177136007313844386791276772716917792823618959584085) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d1c3dfb6d3f22ff1
  have hBridge17 : q11EdgeS000G029082P03AtanShifted.hi = N3.frac (1636209382391872910100600902956806948245754452561347078601004550882227827217921714779483831137641962792304286004379759587304940684579321476457157803) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8a2a60d67bad7a01
  have hInt18 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1636209382340715956358010392679350887897439849529884105039998384044600018391847912934199516491275177136007313844386791276772716917792823618959584085 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1636209382340715956358010392679350887897439849529884105039998384044600018391847912934199516491275177136007313844386791276772716917792823618959584085 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G029082P03AtanSeries.lo) = q11EdgeS000G029082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1636209382391872910100600902956806948245754452561347078601004550882227827217921714779483831137641962792304286004379759587304940684579321476457157803 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1636209382391872910100600902956806948245754452561347078601004550882227827217921714779483831137641962792304286004379759587304940684579321476457157803 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G029082P03AtanSeries.hi) = q11EdgeS000G029082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G029082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ade39692a064494a : q11EdgeS000G029082P03AtanPositive.lo = N3.frac (8270017317453589129519080126469157860370068286545459992090400406481838735142987127841280357923148162369198329996841845682129041629710166947181055294460861530200389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81f34fc63eb7d0e6 : q11EdgeS000G029082P03AtanPositive.hi = N3.frac (8270017317458467836834890219125810673372986787203831853171132501581317939302435298726169393586432413617837946866289836098877186923090334003660364552630711080756923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P03AtanPositive_exact : atanP q11EdgeS000G029082P03AtanMagnitude = q11EdgeS000G029082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G029082P03AtanMagnitude q11EdgeS000G029082P03AtanReduced q11EdgeS000G029082P03AtanShifted q11EdgeS000G029082P03AtanPositive
    q11EdgeS000G029082P03AtanReduced_exact q11EdgeS000G029082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P03AtanMagnitude = N3.frac (2226253755259195692471) (64778601137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64778601137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64778601137499999999 rfl
  have hInt7 : (1 : Int) * 64778601137500000000 < (2226253755259195692471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2161475154121695692470 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G029082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G029082P03AtanShifted.lo = N3.frac (1636209382340715956358010392679350887897439849529884105039998384044600018391847912934199516491275177136007313844386791276772716917792823618959584085) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d1c3dfb6d3f22ff1
  have hBridge24 : q11EdgeS000G029082P03AtanShifted.hi = N3.frac (1636209382391872910100600902956806948245754452561347078601004550882227827217921714779483831137641962792304286004379759587304940684579321476457157803) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8a2a60d67bad7a01
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (1636209382391872910100600902956806948245754452561347078601004550882227827217921714779483831137641962792304286004379759587304940684579321476457157803 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8270017317453589129519080126469157860370068286545459992090400406481838735142987127841280357923148162369198329996841845682129041629710166947181055294460861530200389 : Int) * 100000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082P03AtanShifted.hi) = N3.frac (8270017317453589129519080126469157860370068286545459992090400406481838735142987127841280357923148162369198329996841845682129041629710166947181055294460861530200389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (1636209382340715956358010392679350887897439849529884105039998384044600018391847912934199516491275177136007313844386791276772716917792823618959584085 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8270017317458467836834890219125810673372986787203831853171132501581317939302435298726169393586432413617837946866289836098877186923090334003660364552630711080756923 : Int) * 200000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082P03AtanShifted.lo) = N3.frac (8270017317458467836834890219125810673372986787203831853171132501581317939302435298726169393586432413617837946866289836098877186923090334003660364552630711080756923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G029082P03AtanPositive.lo = N3.frac (8270017317453589129519080126469157860370068286545459992090400406481838735142987127841280357923148162369198329996841845682129041629710166947181055294460861530200389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ade39692a064494a
  have hBridge46 : q11EdgeS000G029082P03AtanPositive.hi = N3.frac (8270017317458467836834890219125810673372986787203831853171132501581317939302435298726169393586432413617837946866289836098877186923090334003660364552630711080756923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_81f34fc63eb7d0e6
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8270017317453589129519080126469157860370068286545459992090400406481838735142987127841280357923148162369198329996841845682129041629710166947181055294460861530200389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8270017317453589129519080126469157860370068286545459992090400406481838735142987127841280357923148162369198329996841845682129041629710166947181055294460861530200389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082P03AtanShifted.hi) = q11EdgeS000G029082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8270017317458467836834890219125810673372986787203831853171132501581317939302435298726169393586432413617837946866289836098877186923090334003660364552630711080756923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8270017317458467836834890219125810673372986787203831853171132501581317939302435298726169393586432413617837946866289836098877186923090334003660364552630711080756923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082P03AtanShifted.lo) = q11EdgeS000G029082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G029082P03AtanValue_exact : atanI q11EdgeS000G029082P03AtanArgument = q11EdgeS000G029082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G029082P03AtanArgument q11EdgeS000G029082P03AtanMagnitude q11EdgeS000G029082P03AtanPositive q11EdgeS000G029082P03AtanValue
    q11EdgeS000G029082P03AtanMagnitude_exact q11EdgeS000G029082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P03AtanArgument = N3.frac (2226253755259195692471) (64778601137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64778601137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64778601137499999999 rfl
  have hInt7 : (0 : Int) * 64778601137500000000 ≤ (2226253755259195692471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226253755259195692471 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G029082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082P03AtanPositive.lo = N3.frac (8270017317453589129519080126469157860370068286545459992090400406481838735142987127841280357923148162369198329996841845682129041629710166947181055294460861530200389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ade39692a064494a
  have hBridge10 : q11EdgeS000G029082P03AtanPositive.hi = N3.frac (8270017317458467836834890219125810673372986787203831853171132501581317939302435298726169393586432413617837946866289836098877186923090334003660364552630711080756923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_81f34fc63eb7d0e6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1695124721073 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8270017317453589129519080126469157860370068286545459992090400406481838735142987127841280357923148162369198329996841845682129041629710166947181055294460861530200389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3983739626862445900487706166451441939462112931282124522415248023362749493547361875961446032729692759767165356804382698050805892979229374592678457393967892858404864 rfl
  have hInt13 : (8270017317453589129519080126469157860370068286545459992090400406481838735142987127841280357923148162369198329996841845682129041629710166947181055294460861530200389 : Int) * 1099511627776 < ((1695124721073 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1380455756170691232636990458916034571251296619817409531022966288096786867198500793346994687351445692415390952413595257894226381819108211299878342606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G029082P03AtanPositive.lo) = N3.frac (1695124721073) 1099511627776 := root129_rdn_cert (1695124721073 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1695124721075 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8270017317458467836834890219125810673372986787203831853171132501581317939302435298726169393586432413617837946866289836098877186923090334003660364552630711080756923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3983739666078343444368728241612224726300476038972878901572246127119101352351653129925588241225659957312358273277206586259154175645267638814559963411404597911093247 rfl
  have hInt17 : (8270017317458467836834890219125810673372986787203831853171132501581317939302435298726169393586432413617837946866289836098877186923090334003660364552630711080756923 : Int) * 1099511627776 ≤ (1695124721075 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1380455716954793688755968383755251784412933512126655151865968184340435008394209539382852478855478494870198035940771369685878099153069947077996836588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G029082P03AtanPositive.hi) = N3.frac (1695124721075) 1099511627776 := root129_rup_cert (1695124721075 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G029082P03AtanValue.lo = N3.frac (1695124721073) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G029082P03AtanValue.hi = N3.frac (1695124721075) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1695124721073 : Int) * 1099511627776 = (1695124721073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G029082P03AtanPositive.lo) = q11EdgeS000G029082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1695124721075 : Int) * 1099511627776 = (1695124721075 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G029082P03AtanPositive.hi) = q11EdgeS000G029082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G029082P03 : EV := ⟨⟨((-739935547961 : Rat) / 1099511627776), ((-739935547955 : Rat) / 1099511627776)⟩, ⟨((158628702325 : Rat) / 274877906944), ((1269029618605 : Rat) / 2199023255552)⟩, ⟨((1695124721073 : Rat) / 1099511627776), ((1695124721075 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G029082P03AtU_exact : edge q11EdgeS000G029082P03U q11EdgeS000G029082Y = q11EdgeS000G029082P03 := by
  refine q11Edge082_exact q11EdgeS000G029082P03U q11EdgeS000G029082Y q11EdgeS000G029082P03LogArgument q11EdgeS000G029082P03AtanArgument q11EdgeS000G029082P03LogValue q11EdgeS000G029082P03AtanValue q11EdgeS000G029082P03
    q11EdgeS000G029082P03LogArgument_exact q11EdgeS000G029082P03AtanArgument_exact q11EdgeS000G029082P03LogValue_exact q11EdgeS000G029082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P03U = N3.frac (2226253755259195692471) (1250640150594432801250) := rfl
  have hBridge5 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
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
  have hInt17 : 0 < (1250640150594432801250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250640150594432801249 rfl
  have hInt18 : (0 : Int) * 1250640150594432801250 ≤ (2226253755259195692471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226253755259195692471 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G029082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000512120475546241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000512120475546240 rfl
  have hInt22 : (0 : Int) * 1000512120475546241 ≤ (51822880910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51822880910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G029082P03LogValue.lo = N3.frac (158628702325) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G029082P03LogValue.hi = N3.frac (1269029618605) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (158628702325 : Int) * (274877906944 : Int) = (158628702325 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P03LogValue.lo) = N3.frac (158628702325) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1269029618605 : Int) * (2199023255552 : Int) = (1269029618605 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P03LogValue.hi) = N3.frac (1269029618605) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G029082P03AtanValue.lo = N3.frac (1695124721073) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G029082P03AtanValue.hi = N3.frac (1695124721075) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((158628702325 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-116249204619 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P03LogValue.lo) - (1 : Rat)) = N3.frac (-116249204619) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250640150594432801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343773346935526645826458746880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2226253755259195692471 : Int) * (-116249204619 : Int) * (343773346935526645826458746880000 : Int) = (-258800228328943387435424676723549 : Int) * 1250640150594432801250 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P03LogValue.lo) - (1 : Rat))) = N3.frac (-258800228328943387435424676723549) (343773346935526645826458746880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51822880910000000 : Int) * (1695124721073 : Int) * (8594333673388166145661468672 : Int) = (686298801154398800128359375 : Int) * 1000512120475546241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G029082Y * q11EdgeS000G029082P03AtanValue.lo) = N3.frac (686298801154398800128359375) (8594333673388166145661468672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343773346935526645826458746880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343773346935526645826458746880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-258800228328943387435424676723549 : Int) * 8594333673388166145661468672 + (686298801154398800128359375 : Int) * 343773346935526645826458746880000) * (343773346935526645826458746880000 : Int) = (-231348276282767435430290301723549 : Int) * 343773346935526645826458746880000 * 8594333673388166145661468672 := rfl
  have hBridge57 : ((q11EdgeS000G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P03AtanValue.lo)) = N3.frac (-231348276282767435430290301723549) (343773346935526645826458746880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1269029618605 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929993636947 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929993636947) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250640150594432801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2750186775484213166611669975040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2226253755259195692471 : Int) * (-929993636947 : Int) * (2750186775484213166611669975040000 : Int) = (-2070401826620415830707101435326037 : Int) * 1250640150594432801250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2070401826620415830707101435326037) (2750186775484213166611669975040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51822880910000000 : Int) * (1695124721075 : Int) * (8594333673388166145661468672 : Int) = (686298801155208532642578125 : Int) * 1000512120475546241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G029082Y * q11EdgeS000G029082P03AtanValue.hi) = N3.frac (686298801155208532642578125) (8594333673388166145661468672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2750186775484213166611669975040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2750186775484213166611669975040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2070401826620415830707101435326037 : Int) * 8594333673388166145661468672 + (686298801155208532642578125 : Int) * 2750186775484213166611669975040000) * (2750186775484213166611669975040000 : Int) = (-1850786210250749100261476435326037 : Int) * 2750186775484213166611669975040000 * 8594333673388166145661468672 := rfl
  have hBridge77 : ((q11EdgeS000G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P03AtanValue.hi)) = N3.frac (-1850786210250749100261476435326037) (2750186775484213166611669975040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343773346935526645826458746880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-739935547961 : Int) * 343773346935526645826458746880000 ≤ (-231348276282767435430290301723549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288471429713661960528659769982976 rfl
  have hInt80 : (-231348276282767435430290301723549 : Int) * 1099511627776 < ((-739935547961 : Int)+1) * 343773346935526645826458746880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55301917221864685297798976897023 rfl
  have hBridge81 : (rdn ((q11EdgeS000G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P03AtanValue.lo))) = N3.frac (-739935547961) 1099511627776 := root129_rdn_cert (-739935547961 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2750186775484213166611669975040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-739935547955 : Int)-1) * 2750186775484213166611669975040000 < (-1850786210250749100261476435326037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1080696312452564215058311873036287 rfl
  have hInt84 : (-1850786210250749100261476435326037 : Int) * 1099511627776 ≤ (-739935547955 : Int) * 2750186775484213166611669975040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1669490463031648951553358102003712 rfl
  have hBridge85 : (rup ((q11EdgeS000G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P03AtanValue.hi))) = N3.frac (-739935547955) 1099511627776 := root129_rup_cert (-739935547955 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G029082P03.g.lo = N3.frac (-739935547961) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-739935547961 : Int) * 1099511627776 = (-739935547961 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P03AtanValue.lo))) = q11EdgeS000G029082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G029082P03.g.hi = N3.frac (-739935547955) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-739935547955 : Int) * 1099511627776 = (-739935547955 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P03AtanValue.hi))) = q11EdgeS000G029082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G029082P03.l.lo = N3.frac (158628702325) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (158628702325 : Int) * 274877906944 = (158628702325 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P03LogValue.lo) = q11EdgeS000G029082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G029082P03.l.hi = N3.frac (1269029618605) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1269029618605 : Int) * 2199023255552 = (1269029618605 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P03LogValue.hi) = q11EdgeS000G029082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G029082P03.a.lo = N3.frac (1695124721073) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1695124721073 : Int) * 1099511627776 = (1695124721073 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G029082P03AtanValue.lo = q11EdgeS000G029082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G029082P03.a.hi = N3.frac (1695124721075) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1695124721075 : Int) * 1099511627776 = (1695124721075 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G029082P03AtanValue.hi = q11EdgeS000G029082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G029082P03_exact : edge (q11EdgeS000G029082X - pinnedEdge 3) q11EdgeS000G029082Y = q11EdgeS000G029082P03 := by
  rw [q11EdgeS000G029082P03U_exact]
  exact q11EdgeS000G029082P03AtU_exact

end Li2Lean.P0.Q11Data
end
