/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G009.Coordinates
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
def q11EdgeS003G009082E0U : Rat := ((12024010947766020327121 : Rat) / 5053189428987880645000)
def q11EdgeS003G009082E0LogArgument : Rat := ((145971492694773834859664137128736563848148641 : Rat) / 25534723405234863247855550288765616025000000)
def q11EdgeS003G009082E0AtanArgument : Rat := ((12024010947766020327121 : Rat) / 1180954454150000000000)
theorem q11EdgeS003G009082E0U_exact : q11EdgeS003G009082X = q11EdgeS003G009082E0U := by
  have hBridge1 : q11EdgeS003G009082X = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hBridge2 : q11EdgeS003G009082E0U = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12024010947766020327121 : Int) * 5053189428987880645000 = (12024010947766020327121 : Int) * 5053189428987880645000 := rfl
  have hBridge6 : q11EdgeS003G009082X = q11EdgeS003G009082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G009082E0LogArgument_exact : q11EdgeS003G009082E0U ^ 2 + q11EdgeS003G009082Y ^ 2 = q11EdgeS003G009082E0LogArgument := by
  have hBridge1 : q11EdgeS003G009082E0U = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hInt2 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12024010947766020327121 : Int) * (12024010947766020327121 : Int) * (25534723405234863247855550288765616025000000 : Int) = (144576839271997110407441637128736563848148641 : Int) * 5053189428987880645000 * 5053189428987880645000 := rfl
  have hBridge6 : (q11EdgeS003G009082E0U * q11EdgeS003G009082E0U) = N3.frac (144576839271997110407441637128736563848148641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E0U ^ 2) = (q11EdgeS003G009082E0U * q11EdgeS003G009082E0U) := pow_two q11EdgeS003G009082E0U
  have hBridge8 : (q11EdgeS003G009082E0U ^ 2) = N3.frac (144576839271997110407441637128736563848148641) (25534723405234863247855550288765616025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt10 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1021388936209394529914222011550624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (236190890830000000 : Int) * (236190890830000000 : Int) * (1021388936209394529914222011550624641 : Int) = (55786136911068978088900000000000000 : Int) * 1010637885797576129 * 1010637885797576129 := rfl
  have hBridge14 : (q11EdgeS003G009082Y * q11EdgeS003G009082Y) = N3.frac (55786136911068978088900000000000000) (1021388936209394529914222011550624641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G009082Y ^ 2) = (q11EdgeS003G009082Y * q11EdgeS003G009082Y) := pow_two q11EdgeS003G009082Y
  have hBridge16 : (q11EdgeS003G009082Y ^ 2) = N3.frac (55786136911068978088900000000000000) (1021388936209394529914222011550624641) := hBridge15.trans hBridge14
  have hInt17 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1021388936209394529914222011550624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144576839271997110407441637128736563848148641 : Int) * 1021388936209394529914222011550624641 + (55786136911068978088900000000000000 : Int) * 25534723405234863247855550288765616025000000) * (25534723405234863247855550288765616025000000 : Int) = (145971492694773834859664137128736563848148641 : Int) * 25534723405234863247855550288765616025000000 * 1021388936209394529914222011550624641 := rfl
  have hBridge21 : ((q11EdgeS003G009082E0U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = N3.frac (145971492694773834859664137128736563848148641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G009082E0LogArgument = N3.frac (145971492694773834859664137128736563848148641) (25534723405234863247855550288765616025000000) := rfl
  have hInt23 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145971492694773834859664137128736563848148641 : Int) * 25534723405234863247855550288765616025000000 = (145971492694773834859664137128736563848148641 : Int) * 25534723405234863247855550288765616025000000 := rfl
  have hBridge26 : ((q11EdgeS003G009082E0U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = q11EdgeS003G009082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G009082E0AtanArgument_exact : q11EdgeS003G009082E0U / q11EdgeS003G009082Y = q11EdgeS003G009082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G009082E0U = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hBridge2 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236190890830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12024010947766020327121 : Int) * 1010637885797576129 * (1180954454150000000000 : Int) = (12024010947766020327121 : Int) * 5053189428987880645000 * (236190890830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G009082E0U / q11EdgeS003G009082Y) = N3.frac (12024010947766020327121) (1180954454150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G009082E0AtanArgument = N3.frac (12024010947766020327121) (1180954454150000000000) := rfl
  have hInt10 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12024010947766020327121 : Int) * 1180954454150000000000 = (12024010947766020327121 : Int) * 1180954454150000000000 := rfl
  have hBridge13 : (q11EdgeS003G009082E0U / q11EdgeS003G009082Y) = q11EdgeS003G009082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G009082E0LogK : Int := 3
def q11EdgeS003G009082E0LogDown : Rat := ((785681868345 : Rat) / 1099511627776)
def q11EdgeS003G009082E0LogUp : Rat := ((392840934173 : Rat) / 549755813888)
def q11EdgeS003G009082E0LogY : Rat := ((-313829759431 : Rat) / 1885193496121)
theorem q11EdgeS003G009082E0LogK_exact : logRed q11EdgeS003G009082E0LogArgument = q11EdgeS003G009082E0LogK := by
  have hBridge1 : q11EdgeS003G009082E0LogArgument = N3.frac (145971492694773834859664137128736563848148641) (25534723405234863247855550288765616025000000) := rfl
  have hInt2 : (25534723405234863247855550288765616025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3367857125583175999513153831039941414916961 : Int) * 145971492694773834859664137128736563848148641 + (-19252651536586512748195603334995344035994264 : Int) * 25534723405234863247855550288765616025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G009082E0LogArgument.num = (145971492694773834859664137128736563848148641 : Int) ∧ q11EdgeS003G009082E0LogArgument.den = (25534723405234863247855550288765616025000000 : Nat) := N3.canonical hInt2 (3367857125583175999513153831039941414916961) (-19252651536586512748195603334995344035994264) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145971492694773834859664137128736563848148641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145971492694773834859664137128736563848148641 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145971492694773834859664137128736563848148641 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25534723405234863247855550288765616025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25534723405234863247855550288765616025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25534723405234863247855550288765616025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102138893620939452991422201155062464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145971492694773834859664137128736563848148641 : Int) * 1 * (102138893620939452991422201155062464100000000 : Int) = (145971492694773834859664137128736563848148641 : Int) * 25534723405234863247855550288765616025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G009082E0LogArgument / pow2z (2 : Int)) = N3.frac (145971492694773834859664137128736563848148641) (102138893620939452991422201155062464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (102138893620939452991422201155062464100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102138893620939452991422201155062464099999999 rfl
  have hInt41 : (4 : Int) * 102138893620939452991422201155062464100000000 < (145971492694773834859664137128736563848148641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29358903600563692613303606765959835144445922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G009082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G009082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G009082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145971492694773834859664137128736563848148641 : Int) - (Nat.log2 25534723405234863247855550288765616025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G009082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G009082E0LogDown_exact : rdn (q11EdgeS003G009082E0LogArgument / pow2z q11EdgeS003G009082E0LogK) = q11EdgeS003G009082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G009082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G009082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082E0LogArgument = N3.frac (145971492694773834859664137128736563848148641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (204277787241878905982844402310124928200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145971492694773834859664137128736563848148641 : Int) * 1 * (204277787241878905982844402310124928200000000 : Int) = (145971492694773834859664137128736563848148641 : Int) * 25534723405234863247855550288765616025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082E0LogArgument / pow2z q11EdgeS003G009082E0LogK) = N3.frac (145971492694773834859664137128736563848148641) (204277787241878905982844402310124928200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (204277787241878905982844402310124928200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (785681868345 : Int) * 204277787241878905982844402310124928200000000 ≤ (145971492694773834859664137128736563848148641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141448613877339414623830484431888920912252416 rfl
  have hInt18 : (145971492694773834859664137128736563848148641 : Int) * 1099511627776 < ((785681868345 : Int)+1) * 204277787241878905982844402310124928200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62829173364539491359013917878236007287747583 rfl
  have hBridge19 : (rdn (q11EdgeS003G009082E0LogArgument / pow2z q11EdgeS003G009082E0LogK)) = N3.frac (785681868345) 1099511627776 := root129_rdn_cert (785681868345 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082E0LogDown = N3.frac (785681868345) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (785681868345 : Int) * 1099511627776 = (785681868345 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G009082E0LogArgument / pow2z q11EdgeS003G009082E0LogK)) = q11EdgeS003G009082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082E0LogUp_exact : rup (q11EdgeS003G009082E0LogArgument / pow2z q11EdgeS003G009082E0LogK) = q11EdgeS003G009082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G009082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G009082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082E0LogArgument = N3.frac (145971492694773834859664137128736563848148641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (204277787241878905982844402310124928200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145971492694773834859664137128736563848148641 : Int) * 1 * (204277787241878905982844402310124928200000000 : Int) = (145971492694773834859664137128736563848148641 : Int) * 25534723405234863247855550288765616025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082E0LogArgument / pow2z q11EdgeS003G009082E0LogK) = N3.frac (145971492694773834859664137128736563848148641) (204277787241878905982844402310124928200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (204277787241878905982844402310124928200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((785681868346 : Int)-1) * 204277787241878905982844402310124928200000000 < (145971492694773834859664137128736563848148641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141448613877339414623830484431888920912252415 rfl
  have hInt18 : (145971492694773834859664137128736563848148641 : Int) * 1099511627776 ≤ (785681868346 : Int) * 204277787241878905982844402310124928200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62829173364539491359013917878236007287747584 rfl
  have hBridge19 : (rup (q11EdgeS003G009082E0LogArgument / pow2z q11EdgeS003G009082E0LogK)) = N3.frac (785681868346) 1099511627776 := root129_rup_cert (785681868346 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082E0LogUp = N3.frac (392840934173) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (785681868346 : Int) * 549755813888 = (392840934173 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G009082E0LogArgument / pow2z q11EdgeS003G009082E0LogK)) = q11EdgeS003G009082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082E0LogY_exact : logCoordinate q11EdgeS003G009082E0LogDown = q11EdgeS003G009082E0LogY := by
  have hBridge1 : q11EdgeS003G009082E0LogDown = N3.frac (785681868345) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((785681868345 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-313829759431 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G009082E0LogDown - (1 : Rat)) = N3.frac (-313829759431) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((785681868345 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1885193496121 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G009082E0LogDown + (1 : Rat)) = N3.frac (1885193496121) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-313829759431 : Int) * 1099511627776 * (1885193496121 : Int) = (-313829759431 : Int) * 1099511627776 * (1885193496121 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G009082E0LogDown - (1 : Rat)) / (q11EdgeS003G009082E0LogDown + (1 : Rat))) = N3.frac (-313829759431) (1885193496121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G009082E0LogDown = ((q11EdgeS003G009082E0LogDown - (1 : Rat)) / (q11EdgeS003G009082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G009082E0LogDown = N3.frac (-313829759431) (1885193496121) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G009082E0LogY = N3.frac (-313829759431) (1885193496121) := rfl
  have hInt23 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-313829759431 : Int) * 1885193496121 = (-313829759431 : Int) * 1885193496121 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G009082E0LogDown = q11EdgeS003G009082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G009082E0LogH0 : Rat := ((1983003039183575454848854457181689760689030199956518136911512826223205819589513482247470278313114522221498800880888617183712428 : Rat) / 1964547648703795395008801232817574444081553294176054395341312932201285623568994453934586594442183783107440090607014721740281465)
def q11EdgeS003G009082E0LogH1 : Rat := ((187385072304858202166153277728452149787466034995858653030217057027251072071899825595999226862018190883 : Rat) / 552777937605840407639327061985631321598672918750430112875940267354103676562685437574887320030855457865)
def q11EdgeS003G009082E0LogH2 : Rat := ((31737107977841232273693441991710690729605259089894388406654946673232512900448 : Rat) / 155538832822597376092589069950147651136866492161451687479243698975765971178265)
def q11EdgeS003G009082E0LogH3 : Rat := ((1277991775562198837227842135677506832018949817061519 : Rat) / 8753000751294922658217178040367713819683182232336533)
def q11EdgeS003G009082E0LogH4 : Rat := ((39979901757126781263506900 : Rat) / 351841497263874965362617459)
def q11EdgeS003G009082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082E0LogP1 : Rat := ((98489117904519333443761 : Rat) / 3553954517816918842046641)
def q11EdgeS003G009082E0LogP2 : Rat := ((9700106345610310738764404671619696659749825121 : Rat) / 12630592714711288107095495007745618787421619382881)
def q11EdgeS003G009082E0LogP3 : Rat := ((955354917559190056821558526522792545286972750893576131740806438520081 : Rat) / 44888552041153643893965099552712164830264499902294859301369032893438952721)
def q11EdgeS003G009082E0LogP4 : Rat := ((94092063116149417164392957628502875395547213487195103103952650573956170908198179190082664641 : Rat) / 159531872324917866562576352665405864819241823593197723773720134878529199585190602474714955275860161)
def q11EdgeS003G009082E0LogP5 : Rat := ((9267044298125914748753466600210713123987336699708877713282001469583153778699561781905802428720196228510277796754801 : Rat) / 566969018384933735933275969067121051682987963687172985668488580721871752833764633170154861310875550680357890507074955769201)
def q11EdgeS003G009082E0LogP6 : Rat := ((912703018504526829956664179481747395003783297075499881722963381327859666835441546276296192732331684168780213439620870926028550433440246561 : Rat) / 2014982104351358969541092120665484426108949799890608678743710903339732959156364340460837941999132019083760597898521286131412141476234383197273303841)
theorem q11EdgeS003G009082E0LogH6_exact : hsum (q11EdgeS003G009082E0LogY ^ 2) 6 0 = q11EdgeS003G009082E0LogH6 := by
  have hBridge1 : q11EdgeS003G009082E0LogY = N3.frac (-313829759431) (1885193496121) := rfl
  have hInt2 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-313829759431 : Int) * (-313829759431 : Int) * (3553954517816918842046641 : Int) = (98489117904519333443761 : Int) * 1885193496121 * 1885193496121 := rfl
  have hBridge6 : (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) = N3.frac (98489117904519333443761) (3553954517816918842046641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E0LogY ^ 2) = (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) := pow_two q11EdgeS003G009082E0LogY
  have hBridge8 : (q11EdgeS003G009082E0LogY ^ 2) = N3.frac (98489117904519333443761) (3553954517816918842046641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G009082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G009082E0LogH5_exact : hsum (q11EdgeS003G009082E0LogY ^ 2) 5 1 = q11EdgeS003G009082E0LogH5 := by
  have hBridge1 : q11EdgeS003G009082E0LogY = N3.frac (-313829759431) (1885193496121) := rfl
  have hInt2 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-313829759431 : Int) * (-313829759431 : Int) * (3553954517816918842046641 : Int) = (98489117904519333443761 : Int) * 1885193496121 * 1885193496121 := rfl
  have hBridge6 : (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) = N3.frac (98489117904519333443761) (3553954517816918842046641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E0LogY ^ 2) = (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) := pow_two q11EdgeS003G009082E0LogY
  have hBridge8 : (q11EdgeS003G009082E0LogY ^ 2) = N3.frac (98489117904519333443761) (3553954517816918842046641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98489117904519333443761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3553954517816918842046641 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G009082E0LogY ^ 2) * q11EdgeS003G009082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082E0LogY ^ 2) * q11EdgeS003G009082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082E0LogY ^ 2) * q11EdgeS003G009082E0LogH6)) = q11EdgeS003G009082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082E0LogY ^ 2) 5 0 q11EdgeS003G009082E0LogH6 q11EdgeS003G009082E0LogH5 q11EdgeS003G009082E0LogH6_exact hBridge32
theorem q11EdgeS003G009082E0LogH4_exact : hsum (q11EdgeS003G009082E0LogY ^ 2) 4 2 = q11EdgeS003G009082E0LogH4 := by
  have hBridge1 : q11EdgeS003G009082E0LogY = N3.frac (-313829759431) (1885193496121) := rfl
  have hInt2 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-313829759431 : Int) * (-313829759431 : Int) * (3553954517816918842046641 : Int) = (98489117904519333443761 : Int) * 1885193496121 * 1885193496121 := rfl
  have hBridge6 : (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) = N3.frac (98489117904519333443761) (3553954517816918842046641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E0LogY ^ 2) = (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) := pow_two q11EdgeS003G009082E0LogY
  have hBridge8 : (q11EdgeS003G009082E0LogY ^ 2) = N3.frac (98489117904519333443761) (3553954517816918842046641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082E0LogH4 = N3.frac (39979901757126781263506900) (351841497263874965362617459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39093499695986107262513051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98489117904519333443761 : Int) * (1 : Int) * (39093499695986107262513051 : Int) = (98489117904519333443761 : Int) * 3553954517816918842046641 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G009082E0LogY ^ 2) * q11EdgeS003G009082E0LogH5) = N3.frac (98489117904519333443761) (39093499695986107262513051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39093499695986107262513051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (351841497263874965362617459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39093499695986107262513051 + (98489117904519333443761 : Int) * 9) * (351841497263874965362617459 : Int) = (39979901757126781263506900 : Int) * 9 * 39093499695986107262513051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082E0LogY ^ 2) * q11EdgeS003G009082E0LogH5)) = N3.frac (39979901757126781263506900) (351841497263874965362617459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (351841497263874965362617459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (351841497263874965362617459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39979901757126781263506900 : Int) * 351841497263874965362617459 = (39979901757126781263506900 : Int) * 351841497263874965362617459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082E0LogY ^ 2) * q11EdgeS003G009082E0LogH5)) = q11EdgeS003G009082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082E0LogY ^ 2) 4 1 q11EdgeS003G009082E0LogH5 q11EdgeS003G009082E0LogH4 q11EdgeS003G009082E0LogH5_exact hBridge32
theorem q11EdgeS003G009082E0LogH3_exact : hsum (q11EdgeS003G009082E0LogY ^ 2) 3 3 = q11EdgeS003G009082E0LogH3 := by
  have hBridge1 : q11EdgeS003G009082E0LogY = N3.frac (-313829759431) (1885193496121) := rfl
  have hInt2 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-313829759431 : Int) * (-313829759431 : Int) * (3553954517816918842046641 : Int) = (98489117904519333443761 : Int) * 1885193496121 * 1885193496121 := rfl
  have hBridge6 : (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) = N3.frac (98489117904519333443761) (3553954517816918842046641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E0LogY ^ 2) = (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) := pow_two q11EdgeS003G009082E0LogY
  have hBridge8 : (q11EdgeS003G009082E0LogY ^ 2) = N3.frac (98489117904519333443761) (3553954517816918842046641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082E0LogH3 = N3.frac (1277991775562198837227842135677506832018949817061519) (8753000751294922658217178040367713819683182232336533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082E0LogH4 = N3.frac (39979901757126781263506900) (351841497263874965362617459) := rfl
  have hInt19 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (351841497263874965362617459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1250428678756417522602454005766816259954740318905219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98489117904519333443761 : Int) * (39979901757126781263506900 : Int) * (1250428678756417522602454005766816259954740318905219 : Int) = (3937585257968759232198304272955796009172785450900 : Int) * 3553954517816918842046641 * 351841497263874965362617459 := rfl
  have hBridge23 : ((q11EdgeS003G009082E0LogY ^ 2) * q11EdgeS003G009082E0LogH4) = N3.frac (3937585257968759232198304272955796009172785450900) (1250428678756417522602454005766816259954740318905219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1250428678756417522602454005766816259954740318905219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8753000751294922658217178040367713819683182232336533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1250428678756417522602454005766816259954740318905219 + (3937585257968759232198304272955796009172785450900 : Int) * 7) * (8753000751294922658217178040367713819683182232336533 : Int) = (1277991775562198837227842135677506832018949817061519 : Int) * 7 * 1250428678756417522602454005766816259954740318905219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082E0LogY ^ 2) * q11EdgeS003G009082E0LogH4)) = N3.frac (1277991775562198837227842135677506832018949817061519) (8753000751294922658217178040367713819683182232336533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8753000751294922658217178040367713819683182232336533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8753000751294922658217178040367713819683182232336533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1277991775562198837227842135677506832018949817061519 : Int) * 8753000751294922658217178040367713819683182232336533 = (1277991775562198837227842135677506832018949817061519 : Int) * 8753000751294922658217178040367713819683182232336533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082E0LogY ^ 2) * q11EdgeS003G009082E0LogH4)) = q11EdgeS003G009082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082E0LogY ^ 2) 3 2 q11EdgeS003G009082E0LogH4 q11EdgeS003G009082E0LogH3 q11EdgeS003G009082E0LogH4_exact hBridge32
theorem q11EdgeS003G009082E0LogH2_exact : hsum (q11EdgeS003G009082E0LogY ^ 2) 2 4 = q11EdgeS003G009082E0LogH2 := by
  have hBridge1 : q11EdgeS003G009082E0LogY = N3.frac (-313829759431) (1885193496121) := rfl
  have hInt2 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-313829759431 : Int) * (-313829759431 : Int) * (3553954517816918842046641 : Int) = (98489117904519333443761 : Int) * 1885193496121 * 1885193496121 := rfl
  have hBridge6 : (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) = N3.frac (98489117904519333443761) (3553954517816918842046641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E0LogY ^ 2) = (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) := pow_two q11EdgeS003G009082E0LogY
  have hBridge8 : (q11EdgeS003G009082E0LogY ^ 2) = N3.frac (98489117904519333443761) (3553954517816918842046641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082E0LogH2 = N3.frac (31737107977841232273693441991710690729605259089894388406654946673232512900448) (155538832822597376092589069950147651136866492161451687479243698975765971178265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082E0LogH3 = N3.frac (1277991775562198837227842135677506832018949817061519) (8753000751294922658217178040367713819683182232336533) := rfl
  have hInt19 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8753000751294922658217178040367713819683182232336533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31107766564519475218517813990029530227373298432290337495848739795153194235653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98489117904519333443761 : Int) * (1277991775562198837227842135677506832018949817061519 : Int) * (31107766564519475218517813990029530227373298432290337495848739795153194235653 : Int) = (125868282664351411035125600336232100446392131520810182161241375615863732959 : Int) * 3553954517816918842046641 * 8753000751294922658217178040367713819683182232336533 := rfl
  have hBridge23 : ((q11EdgeS003G009082E0LogY ^ 2) * q11EdgeS003G009082E0LogH3) = N3.frac (125868282664351411035125600336232100446392131520810182161241375615863732959) (31107766564519475218517813990029530227373298432290337495848739795153194235653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31107766564519475218517813990029530227373298432290337495848739795153194235653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (155538832822597376092589069950147651136866492161451687479243698975765971178265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31107766564519475218517813990029530227373298432290337495848739795153194235653 + (125868282664351411035125600336232100446392131520810182161241375615863732959 : Int) * 5) * (155538832822597376092589069950147651136866492161451687479243698975765971178265 : Int) = (31737107977841232273693441991710690729605259089894388406654946673232512900448 : Int) * 5 * 31107766564519475218517813990029530227373298432290337495848739795153194235653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082E0LogY ^ 2) * q11EdgeS003G009082E0LogH3)) = N3.frac (31737107977841232273693441991710690729605259089894388406654946673232512900448) (155538832822597376092589069950147651136866492161451687479243698975765971178265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (155538832822597376092589069950147651136866492161451687479243698975765971178265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (155538832822597376092589069950147651136866492161451687479243698975765971178265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31737107977841232273693441991710690729605259089894388406654946673232512900448 : Int) * 155538832822597376092589069950147651136866492161451687479243698975765971178265 = (31737107977841232273693441991710690729605259089894388406654946673232512900448 : Int) * 155538832822597376092589069950147651136866492161451687479243698975765971178265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082E0LogY ^ 2) * q11EdgeS003G009082E0LogH3)) = q11EdgeS003G009082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082E0LogY ^ 2) 2 3 q11EdgeS003G009082E0LogH3 q11EdgeS003G009082E0LogH2 q11EdgeS003G009082E0LogH3_exact hBridge32
theorem q11EdgeS003G009082E0LogH1_exact : hsum (q11EdgeS003G009082E0LogY ^ 2) 1 5 = q11EdgeS003G009082E0LogH1 := by
  have hBridge1 : q11EdgeS003G009082E0LogY = N3.frac (-313829759431) (1885193496121) := rfl
  have hInt2 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-313829759431 : Int) * (-313829759431 : Int) * (3553954517816918842046641 : Int) = (98489117904519333443761 : Int) * 1885193496121 * 1885193496121 := rfl
  have hBridge6 : (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) = N3.frac (98489117904519333443761) (3553954517816918842046641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E0LogY ^ 2) = (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) := pow_two q11EdgeS003G009082E0LogY
  have hBridge8 : (q11EdgeS003G009082E0LogY ^ 2) = N3.frac (98489117904519333443761) (3553954517816918842046641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082E0LogH1 = N3.frac (187385072304858202166153277728452149787466034995858653030217057027251072071899825595999226862018190883) (552777937605840407639327061985631321598672918750430112875940267354103676562685437574887320030855457865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082E0LogH2 = N3.frac (31737107977841232273693441991710690729605259089894388406654946673232512900448) (155538832822597376092589069950147651136866492161451687479243698975765971178265) := rfl
  have hInt19 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (155538832822597376092589069950147651136866492161451687479243698975765971178265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (552777937605840407639327061985631321598672918750430112875940267354103676562685437574887320030855457865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98489117904519333443761 : Int) * (31737107977841232273693441991710690729605259089894388406654946673232512900448 : Int) * (552777937605840407639327061985631321598672918750430112875940267354103676562685437574887320030855457865 : Int) = (3125759769578066286377590399908375921241728745715282071570301242549846551004679737703453518399704928 : Int) * 3553954517816918842046641 * 155538832822597376092589069950147651136866492161451687479243698975765971178265 := rfl
  have hBridge23 : ((q11EdgeS003G009082E0LogY ^ 2) * q11EdgeS003G009082E0LogH2) = N3.frac (3125759769578066286377590399908375921241728745715282071570301242549846551004679737703453518399704928) (552777937605840407639327061985631321598672918750430112875940267354103676562685437574887320030855457865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (552777937605840407639327061985631321598672918750430112875940267354103676562685437574887320030855457865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (552777937605840407639327061985631321598672918750430112875940267354103676562685437574887320030855457865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 552777937605840407639327061985631321598672918750430112875940267354103676562685437574887320030855457865 + (3125759769578066286377590399908375921241728745715282071570301242549846551004679737703453518399704928 : Int) * 3) * (552777937605840407639327061985631321598672918750430112875940267354103676562685437574887320030855457865 : Int) = (187385072304858202166153277728452149787466034995858653030217057027251072071899825595999226862018190883 : Int) * 3 * 552777937605840407639327061985631321598672918750430112875940267354103676562685437574887320030855457865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082E0LogY ^ 2) * q11EdgeS003G009082E0LogH2)) = N3.frac (187385072304858202166153277728452149787466034995858653030217057027251072071899825595999226862018190883) (552777937605840407639327061985631321598672918750430112875940267354103676562685437574887320030855457865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (552777937605840407639327061985631321598672918750430112875940267354103676562685437574887320030855457865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (552777937605840407639327061985631321598672918750430112875940267354103676562685437574887320030855457865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (187385072304858202166153277728452149787466034995858653030217057027251072071899825595999226862018190883 : Int) * 552777937605840407639327061985631321598672918750430112875940267354103676562685437574887320030855457865 = (187385072304858202166153277728452149787466034995858653030217057027251072071899825595999226862018190883 : Int) * 552777937605840407639327061985631321598672918750430112875940267354103676562685437574887320030855457865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082E0LogY ^ 2) * q11EdgeS003G009082E0LogH2)) = q11EdgeS003G009082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082E0LogY ^ 2) 1 4 q11EdgeS003G009082E0LogH2 q11EdgeS003G009082E0LogH1 q11EdgeS003G009082E0LogH2_exact hBridge32
theorem q11EdgeS003G009082E0LogH0_exact : hsum (q11EdgeS003G009082E0LogY ^ 2) 0 6 = q11EdgeS003G009082E0LogH0 := by
  have hBridge1 : q11EdgeS003G009082E0LogY = N3.frac (-313829759431) (1885193496121) := rfl
  have hInt2 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-313829759431 : Int) * (-313829759431 : Int) * (3553954517816918842046641 : Int) = (98489117904519333443761 : Int) * 1885193496121 * 1885193496121 := rfl
  have hBridge6 : (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) = N3.frac (98489117904519333443761) (3553954517816918842046641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E0LogY ^ 2) = (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) := pow_two q11EdgeS003G009082E0LogY
  have hBridge8 : (q11EdgeS003G009082E0LogY ^ 2) = N3.frac (98489117904519333443761) (3553954517816918842046641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082E0LogH0 = N3.frac (1983003039183575454848854457181689760689030199956518136911512826223205819589513482247470278313114522221498800880888617183712428) (1964547648703795395008801232817574444081553294176054395341312932201285623568994453934586594442183783107440090607014721740281465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082E0LogH1 = N3.frac (187385072304858202166153277728452149787466034995858653030217057027251072071899825595999226862018190883) (552777937605840407639327061985631321598672918750430112875940267354103676562685437574887320030855457865) := rfl
  have hInt19 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (552777937605840407639327061985631321598672918750430112875940267354103676562685437574887320030855457865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1964547648703795395008801232817574444081553294176054395341312932201285623568994453934586594442183783107440090607014721740281465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98489117904519333443761 : Int) * (187385072304858202166153277728452149787466034995858653030217057027251072071899825595999226862018190883 : Int) * (1964547648703795395008801232817574444081553294176054395341312932201285623568994453934586594442183783107440090607014721740281465 : Int) = (18455390479780059840053224364115316607476905780463741570199894021920196020519028312883683870930739114058710273873895443430963 : Int) * 3553954517816918842046641 * 552777937605840407639327061985631321598672918750430112875940267354103676562685437574887320030855457865 := rfl
  have hBridge23 : ((q11EdgeS003G009082E0LogY ^ 2) * q11EdgeS003G009082E0LogH1) = N3.frac (18455390479780059840053224364115316607476905780463741570199894021920196020519028312883683870930739114058710273873895443430963) (1964547648703795395008801232817574444081553294176054395341312932201285623568994453934586594442183783107440090607014721740281465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1964547648703795395008801232817574444081553294176054395341312932201285623568994453934586594442183783107440090607014721740281465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1964547648703795395008801232817574444081553294176054395341312932201285623568994453934586594442183783107440090607014721740281465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1964547648703795395008801232817574444081553294176054395341312932201285623568994453934586594442183783107440090607014721740281465 + (18455390479780059840053224364115316607476905780463741570199894021920196020519028312883683870930739114058710273873895443430963 : Int) * 1) * (1964547648703795395008801232817574444081553294176054395341312932201285623568994453934586594442183783107440090607014721740281465 : Int) = (1983003039183575454848854457181689760689030199956518136911512826223205819589513482247470278313114522221498800880888617183712428 : Int) * 1 * 1964547648703795395008801232817574444081553294176054395341312932201285623568994453934586594442183783107440090607014721740281465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082E0LogY ^ 2) * q11EdgeS003G009082E0LogH1)) = N3.frac (1983003039183575454848854457181689760689030199956518136911512826223205819589513482247470278313114522221498800880888617183712428) (1964547648703795395008801232817574444081553294176054395341312932201285623568994453934586594442183783107440090607014721740281465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1964547648703795395008801232817574444081553294176054395341312932201285623568994453934586594442183783107440090607014721740281465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1964547648703795395008801232817574444081553294176054395341312932201285623568994453934586594442183783107440090607014721740281465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1983003039183575454848854457181689760689030199956518136911512826223205819589513482247470278313114522221498800880888617183712428 : Int) * 1964547648703795395008801232817574444081553294176054395341312932201285623568994453934586594442183783107440090607014721740281465 = (1983003039183575454848854457181689760689030199956518136911512826223205819589513482247470278313114522221498800880888617183712428 : Int) * 1964547648703795395008801232817574444081553294176054395341312932201285623568994453934586594442183783107440090607014721740281465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082E0LogY ^ 2) * q11EdgeS003G009082E0LogH1)) = q11EdgeS003G009082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082E0LogY ^ 2) 0 5 q11EdgeS003G009082E0LogH1 q11EdgeS003G009082E0LogH0 q11EdgeS003G009082E0LogH1_exact hBridge32
theorem q11EdgeS003G009082E0LogP0_exact : (q11EdgeS003G009082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G009082E0LogP0 := by
  have hBridge1 : q11EdgeS003G009082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G009082E0LogP1_exact : (q11EdgeS003G009082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G009082E0LogP1 := by
  have hBridge1 : q11EdgeS003G009082E0LogP1 = N3.frac (98489117904519333443761) (3553954517816918842046641) := rfl
  have hBridge2 : q11EdgeS003G009082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082E0LogY = N3.frac (-313829759431) (1885193496121) := rfl
  have hInt4 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-313829759431 : Int) * (-313829759431 : Int) * (3553954517816918842046641 : Int) = (98489117904519333443761 : Int) * 1885193496121 * 1885193496121 := rfl
  have hBridge8 : (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) = N3.frac (98489117904519333443761) (3553954517816918842046641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E0LogY ^ 2) = (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) := pow_two q11EdgeS003G009082E0LogY
  have hBridge10 : (q11EdgeS003G009082E0LogY ^ 2) = N3.frac (98489117904519333443761) (3553954517816918842046641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (98489117904519333443761 : Int) * (3553954517816918842046641 : Int) = (98489117904519333443761 : Int) * 1 * 3553954517816918842046641 := rfl
  have hBridge15 : (q11EdgeS003G009082E0LogP0 * (q11EdgeS003G009082E0LogY ^ 2)) = N3.frac (98489117904519333443761) (3553954517816918842046641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98489117904519333443761 : Int) * 3553954517816918842046641 = (98489117904519333443761 : Int) * 3553954517816918842046641 := rfl
  have hBridge19 : (q11EdgeS003G009082E0LogP0 * (q11EdgeS003G009082E0LogY ^ 2)) = q11EdgeS003G009082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E0LogY ^ 2) 0 q11EdgeS003G009082E0LogP0 q11EdgeS003G009082E0LogP1 q11EdgeS003G009082E0LogP0_exact hBridge19
theorem q11EdgeS003G009082E0LogP2_exact : (q11EdgeS003G009082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G009082E0LogP2 := by
  have hBridge1 : q11EdgeS003G009082E0LogP2 = N3.frac (9700106345610310738764404671619696659749825121) (12630592714711288107095495007745618787421619382881) := rfl
  have hBridge2 : q11EdgeS003G009082E0LogP1 = N3.frac (98489117904519333443761) (3553954517816918842046641) := rfl
  have hBridge3 : q11EdgeS003G009082E0LogY = N3.frac (-313829759431) (1885193496121) := rfl
  have hInt4 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-313829759431 : Int) * (-313829759431 : Int) * (3553954517816918842046641 : Int) = (98489117904519333443761 : Int) * 1885193496121 * 1885193496121 := rfl
  have hBridge8 : (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) = N3.frac (98489117904519333443761) (3553954517816918842046641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E0LogY ^ 2) = (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) := pow_two q11EdgeS003G009082E0LogY
  have hBridge10 : (q11EdgeS003G009082E0LogY ^ 2) = N3.frac (98489117904519333443761) (3553954517816918842046641) := hBridge9.trans hBridge8
  have hInt11 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12630592714711288107095495007745618787421619382881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98489117904519333443761 : Int) * (98489117904519333443761 : Int) * (12630592714711288107095495007745618787421619382881 : Int) = (9700106345610310738764404671619696659749825121 : Int) * 3553954517816918842046641 * 3553954517816918842046641 := rfl
  have hBridge15 : (q11EdgeS003G009082E0LogP1 * (q11EdgeS003G009082E0LogY ^ 2)) = N3.frac (9700106345610310738764404671619696659749825121) (12630592714711288107095495007745618787421619382881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12630592714711288107095495007745618787421619382881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12630592714711288107095495007745618787421619382881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9700106345610310738764404671619696659749825121 : Int) * 12630592714711288107095495007745618787421619382881 = (9700106345610310738764404671619696659749825121 : Int) * 12630592714711288107095495007745618787421619382881 := rfl
  have hBridge19 : (q11EdgeS003G009082E0LogP1 * (q11EdgeS003G009082E0LogY ^ 2)) = q11EdgeS003G009082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E0LogY ^ 2) 1 q11EdgeS003G009082E0LogP1 q11EdgeS003G009082E0LogP2 q11EdgeS003G009082E0LogP1_exact hBridge19
theorem q11EdgeS003G009082E0LogP3_exact : (q11EdgeS003G009082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G009082E0LogP3 := by
  have hBridge1 : q11EdgeS003G009082E0LogP3 = N3.frac (955354917559190056821558526522792545286972750893576131740806438520081) (44888552041153643893965099552712164830264499902294859301369032893438952721) := rfl
  have hBridge2 : q11EdgeS003G009082E0LogP2 = N3.frac (9700106345610310738764404671619696659749825121) (12630592714711288107095495007745618787421619382881) := rfl
  have hBridge3 : q11EdgeS003G009082E0LogY = N3.frac (-313829759431) (1885193496121) := rfl
  have hInt4 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-313829759431 : Int) * (-313829759431 : Int) * (3553954517816918842046641 : Int) = (98489117904519333443761 : Int) * 1885193496121 * 1885193496121 := rfl
  have hBridge8 : (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) = N3.frac (98489117904519333443761) (3553954517816918842046641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E0LogY ^ 2) = (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) := pow_two q11EdgeS003G009082E0LogY
  have hBridge10 : (q11EdgeS003G009082E0LogY ^ 2) = N3.frac (98489117904519333443761) (3553954517816918842046641) := hBridge9.trans hBridge8
  have hInt11 : (12630592714711288107095495007745618787421619382881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44888552041153643893965099552712164830264499902294859301369032893438952721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9700106345610310738764404671619696659749825121 : Int) * (98489117904519333443761 : Int) * (44888552041153643893965099552712164830264499902294859301369032893438952721 : Int) = (955354917559190056821558526522792545286972750893576131740806438520081 : Int) * 12630592714711288107095495007745618787421619382881 * 3553954517816918842046641 := rfl
  have hBridge15 : (q11EdgeS003G009082E0LogP2 * (q11EdgeS003G009082E0LogY ^ 2)) = N3.frac (955354917559190056821558526522792545286972750893576131740806438520081) (44888552041153643893965099552712164830264499902294859301369032893438952721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44888552041153643893965099552712164830264499902294859301369032893438952721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44888552041153643893965099552712164830264499902294859301369032893438952721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (955354917559190056821558526522792545286972750893576131740806438520081 : Int) * 44888552041153643893965099552712164830264499902294859301369032893438952721 = (955354917559190056821558526522792545286972750893576131740806438520081 : Int) * 44888552041153643893965099552712164830264499902294859301369032893438952721 := rfl
  have hBridge19 : (q11EdgeS003G009082E0LogP2 * (q11EdgeS003G009082E0LogY ^ 2)) = q11EdgeS003G009082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E0LogY ^ 2) 2 q11EdgeS003G009082E0LogP2 q11EdgeS003G009082E0LogP3 q11EdgeS003G009082E0LogP2_exact hBridge19
theorem q11EdgeS003G009082E0LogP4_exact : (q11EdgeS003G009082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G009082E0LogP4 := by
  have hBridge1 : q11EdgeS003G009082E0LogP4 = N3.frac (94092063116149417164392957628502875395547213487195103103952650573956170908198179190082664641) (159531872324917866562576352665405864819241823593197723773720134878529199585190602474714955275860161) := rfl
  have hBridge2 : q11EdgeS003G009082E0LogP3 = N3.frac (955354917559190056821558526522792545286972750893576131740806438520081) (44888552041153643893965099552712164830264499902294859301369032893438952721) := rfl
  have hBridge3 : q11EdgeS003G009082E0LogY = N3.frac (-313829759431) (1885193496121) := rfl
  have hInt4 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-313829759431 : Int) * (-313829759431 : Int) * (3553954517816918842046641 : Int) = (98489117904519333443761 : Int) * 1885193496121 * 1885193496121 := rfl
  have hBridge8 : (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) = N3.frac (98489117904519333443761) (3553954517816918842046641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E0LogY ^ 2) = (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) := pow_two q11EdgeS003G009082E0LogY
  have hBridge10 : (q11EdgeS003G009082E0LogY ^ 2) = N3.frac (98489117904519333443761) (3553954517816918842046641) := hBridge9.trans hBridge8
  have hInt11 : (44888552041153643893965099552712164830264499902294859301369032893438952721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (159531872324917866562576352665405864819241823593197723773720134878529199585190602474714955275860161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (955354917559190056821558526522792545286972750893576131740806438520081 : Int) * (98489117904519333443761 : Int) * (159531872324917866562576352665405864819241823593197723773720134878529199585190602474714955275860161 : Int) = (94092063116149417164392957628502875395547213487195103103952650573956170908198179190082664641 : Int) * 44888552041153643893965099552712164830264499902294859301369032893438952721 * 3553954517816918842046641 := rfl
  have hBridge15 : (q11EdgeS003G009082E0LogP3 * (q11EdgeS003G009082E0LogY ^ 2)) = N3.frac (94092063116149417164392957628502875395547213487195103103952650573956170908198179190082664641) (159531872324917866562576352665405864819241823593197723773720134878529199585190602474714955275860161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (159531872324917866562576352665405864819241823593197723773720134878529199585190602474714955275860161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (159531872324917866562576352665405864819241823593197723773720134878529199585190602474714955275860161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94092063116149417164392957628502875395547213487195103103952650573956170908198179190082664641 : Int) * 159531872324917866562576352665405864819241823593197723773720134878529199585190602474714955275860161 = (94092063116149417164392957628502875395547213487195103103952650573956170908198179190082664641 : Int) * 159531872324917866562576352665405864819241823593197723773720134878529199585190602474714955275860161 := rfl
  have hBridge19 : (q11EdgeS003G009082E0LogP3 * (q11EdgeS003G009082E0LogY ^ 2)) = q11EdgeS003G009082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E0LogY ^ 2) 3 q11EdgeS003G009082E0LogP3 q11EdgeS003G009082E0LogP4 q11EdgeS003G009082E0LogP3_exact hBridge19
theorem q11EdgeS003G009082E0LogP5_exact : (q11EdgeS003G009082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G009082E0LogP5 := by
  have hBridge1 : q11EdgeS003G009082E0LogP5 = N3.frac (9267044298125914748753466600210713123987336699708877713282001469583153778699561781905802428720196228510277796754801) (566969018384933735933275969067121051682987963687172985668488580721871752833764633170154861310875550680357890507074955769201) := rfl
  have hBridge2 : q11EdgeS003G009082E0LogP4 = N3.frac (94092063116149417164392957628502875395547213487195103103952650573956170908198179190082664641) (159531872324917866562576352665405864819241823593197723773720134878529199585190602474714955275860161) := rfl
  have hBridge3 : q11EdgeS003G009082E0LogY = N3.frac (-313829759431) (1885193496121) := rfl
  have hInt4 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-313829759431 : Int) * (-313829759431 : Int) * (3553954517816918842046641 : Int) = (98489117904519333443761 : Int) * 1885193496121 * 1885193496121 := rfl
  have hBridge8 : (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) = N3.frac (98489117904519333443761) (3553954517816918842046641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E0LogY ^ 2) = (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) := pow_two q11EdgeS003G009082E0LogY
  have hBridge10 : (q11EdgeS003G009082E0LogY ^ 2) = N3.frac (98489117904519333443761) (3553954517816918842046641) := hBridge9.trans hBridge8
  have hInt11 : (159531872324917866562576352665405864819241823593197723773720134878529199585190602474714955275860161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (566969018384933735933275969067121051682987963687172985668488580721871752833764633170154861310875550680357890507074955769201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94092063116149417164392957628502875395547213487195103103952650573956170908198179190082664641 : Int) * (98489117904519333443761 : Int) * (566969018384933735933275969067121051682987963687172985668488580721871752833764633170154861310875550680357890507074955769201 : Int) = (9267044298125914748753466600210713123987336699708877713282001469583153778699561781905802428720196228510277796754801 : Int) * 159531872324917866562576352665405864819241823593197723773720134878529199585190602474714955275860161 * 3553954517816918842046641 := rfl
  have hBridge15 : (q11EdgeS003G009082E0LogP4 * (q11EdgeS003G009082E0LogY ^ 2)) = N3.frac (9267044298125914748753466600210713123987336699708877713282001469583153778699561781905802428720196228510277796754801) (566969018384933735933275969067121051682987963687172985668488580721871752833764633170154861310875550680357890507074955769201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (566969018384933735933275969067121051682987963687172985668488580721871752833764633170154861310875550680357890507074955769201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (566969018384933735933275969067121051682987963687172985668488580721871752833764633170154861310875550680357890507074955769201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9267044298125914748753466600210713123987336699708877713282001469583153778699561781905802428720196228510277796754801 : Int) * 566969018384933735933275969067121051682987963687172985668488580721871752833764633170154861310875550680357890507074955769201 = (9267044298125914748753466600210713123987336699708877713282001469583153778699561781905802428720196228510277796754801 : Int) * 566969018384933735933275969067121051682987963687172985668488580721871752833764633170154861310875550680357890507074955769201 := rfl
  have hBridge19 : (q11EdgeS003G009082E0LogP4 * (q11EdgeS003G009082E0LogY ^ 2)) = q11EdgeS003G009082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E0LogY ^ 2) 4 q11EdgeS003G009082E0LogP4 q11EdgeS003G009082E0LogP5 q11EdgeS003G009082E0LogP4_exact hBridge19
theorem q11EdgeS003G009082E0LogP6_exact : (q11EdgeS003G009082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G009082E0LogP6 := by
  have hBridge1 : q11EdgeS003G009082E0LogP6 = N3.frac (912703018504526829956664179481747395003783297075499881722963381327859666835441546276296192732331684168780213439620870926028550433440246561) (2014982104351358969541092120665484426108949799890608678743710903339732959156364340460837941999132019083760597898521286131412141476234383197273303841) := rfl
  have hBridge2 : q11EdgeS003G009082E0LogP5 = N3.frac (9267044298125914748753466600210713123987336699708877713282001469583153778699561781905802428720196228510277796754801) (566969018384933735933275969067121051682987963687172985668488580721871752833764633170154861310875550680357890507074955769201) := rfl
  have hBridge3 : q11EdgeS003G009082E0LogY = N3.frac (-313829759431) (1885193496121) := rfl
  have hInt4 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-313829759431 : Int) * (-313829759431 : Int) * (3553954517816918842046641 : Int) = (98489117904519333443761 : Int) * 1885193496121 * 1885193496121 := rfl
  have hBridge8 : (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) = N3.frac (98489117904519333443761) (3553954517816918842046641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E0LogY ^ 2) = (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) := pow_two q11EdgeS003G009082E0LogY
  have hBridge10 : (q11EdgeS003G009082E0LogY ^ 2) = N3.frac (98489117904519333443761) (3553954517816918842046641) := hBridge9.trans hBridge8
  have hInt11 : (566969018384933735933275969067121051682987963687172985668488580721871752833764633170154861310875550680357890507074955769201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2014982104351358969541092120665484426108949799890608678743710903339732959156364340460837941999132019083760597898521286131412141476234383197273303841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9267044298125914748753466600210713123987336699708877713282001469583153778699561781905802428720196228510277796754801 : Int) * (98489117904519333443761 : Int) * (2014982104351358969541092120665484426108949799890608678743710903339732959156364340460837941999132019083760597898521286131412141476234383197273303841 : Int) = (912703018504526829956664179481747395003783297075499881722963381327859666835441546276296192732331684168780213439620870926028550433440246561 : Int) * 566969018384933735933275969067121051682987963687172985668488580721871752833764633170154861310875550680357890507074955769201 * 3553954517816918842046641 := rfl
  have hBridge15 : (q11EdgeS003G009082E0LogP5 * (q11EdgeS003G009082E0LogY ^ 2)) = N3.frac (912703018504526829956664179481747395003783297075499881722963381327859666835441546276296192732331684168780213439620870926028550433440246561) (2014982104351358969541092120665484426108949799890608678743710903339732959156364340460837941999132019083760597898521286131412141476234383197273303841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2014982104351358969541092120665484426108949799890608678743710903339732959156364340460837941999132019083760597898521286131412141476234383197273303841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2014982104351358969541092120665484426108949799890608678743710903339732959156364340460837941999132019083760597898521286131412141476234383197273303841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (912703018504526829956664179481747395003783297075499881722963381327859666835441546276296192732331684168780213439620870926028550433440246561 : Int) * 2014982104351358969541092120665484426108949799890608678743710903339732959156364340460837941999132019083760597898521286131412141476234383197273303841 = (912703018504526829956664179481747395003783297075499881722963381327859666835441546276296192732331684168780213439620870926028550433440246561 : Int) * 2014982104351358969541092120665484426108949799890608678743710903339732959156364340460837941999132019083760597898521286131412141476234383197273303841 := rfl
  have hBridge19 : (q11EdgeS003G009082E0LogP5 * (q11EdgeS003G009082E0LogY ^ 2)) = q11EdgeS003G009082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E0LogY ^ 2) 5 q11EdgeS003G009082E0LogP5 q11EdgeS003G009082E0LogP6 q11EdgeS003G009082E0LogP5_exact hBridge19
def q11EdgeS003G009082E0LogPositive : QI := ⟨((1916857916303 : Rat) / 1099511627776), ((958428958323 : Rat) / 549755813888)⟩
theorem q11EdgeS003G009082E0LogPositive_exact : logPos q11EdgeS003G009082E0LogArgument q11EdgeS003G009082E0LogK = q11EdgeS003G009082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G009082E0LogArgument q11EdgeS003G009082E0LogK q11EdgeS003G009082E0LogDown q11EdgeS003G009082E0LogUp q11EdgeS003G009082E0LogY q11EdgeS003G009082E0LogH0 q11EdgeS003G009082E0LogP6 q11EdgeS003G009082E0LogPositive
    q11EdgeS003G009082E0LogDown_exact q11EdgeS003G009082E0LogUp_exact q11EdgeS003G009082E0LogY_exact q11EdgeS003G009082E0LogH0_exact q11EdgeS003G009082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082E0LogDown = N3.frac (785681868345) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082E0LogUp = N3.frac (392840934173) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G009082E0LogY = N3.frac (-313829759431) (1885193496121) := rfl
  have hBridge7 : q11EdgeS003G009082E0LogH0 = N3.frac (1983003039183575454848854457181689760689030199956518136911512826223205819589513482247470278313114522221498800880888617183712428) (1964547648703795395008801232817574444081553294176054395341312932201285623568994453934586594442183783107440090607014721740281465) := rfl
  have hBridge8 : q11EdgeS003G009082E0LogP6 = N3.frac (912703018504526829956664179481747395003783297075499881722963381327859666835441546276296192732331684168780213439620870926028550433440246561) (2014982104351358969541092120665484426108949799890608678743710903339732959156364340460837941999132019083760597898521286131412141476234383197273303841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (785681868345 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785681868344 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G009082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1885193496121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1885193496120 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-313829759431 : Int) * 1 < (0 : Int) * 1885193496121 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313829759430 rfl
  have hBridge16 : q11EdgeS003G009082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G009082E0LogY) = N3.frac (313829759431) (1885193496121) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-313829759431) (1885193496121))
  have hInt18 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1964547648703795395008801232817574444081553294176054395341312932201285623568994453934586594442183783107440090607014721740281465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3703552450156198174678502189660538045649286471491940373634958421722851485186928212269402586217279593878324965777995096364477200357925697265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-313829759431 : Int) * (1983003039183575454848854457181689760689030199956518136911512826223205819589513482247470278313114522221498800880888617183712428 : Int) * (3703552450156198174678502189660538045649286471491940373634958421722851485186928212269402586217279593878324965777995096364477200357925697265 : Int) = (-622325366737923351641652396763261787855114308453047913567328391587899590671376203304054686651327347001125472376704245616270724010724908468 : Int) * 1885193496121 * 1964547648703795395008801232817574444081553294176054395341312932201285623568994453934586594442183783107440090607014721740281465 := rfl
  have hBridge22 : (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogH0) = N3.frac (-622325366737923351641652396763261787855114308453047913567328391587899590671376203304054686651327347001125472376704245616270724010724908468) (3703552450156198174678502189660538045649286471491940373634958421722851485186928212269402586217279593878324965777995096364477200357925697265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3703552450156198174678502189660538045649286471491940373634958421722851485186928212269402586217279593878324965777995096364477200357925697265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3703552450156198174678502189660538045649286471491940373634958421722851485186928212269402586217279593878324965777995096364477200357925697265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-622325366737923351641652396763261787855114308453047913567328391587899590671376203304054686651327347001125472376704245616270724010724908468 : Int) * (3703552450156198174678502189660538045649286471491940373634958421722851485186928212269402586217279593878324965777995096364477200357925697265 : Int) = (-1244650733475846703283304793526523575710228616906095827134656783175799181342752406608109373302654694002250944753408491232541448021449816936 : Int) * 1 * 3703552450156198174678502189660538045649286471491940373634958421722851485186928212269402586217279593878324965777995096364477200357925697265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogH0)) = N3.frac (-1244650733475846703283304793526523575710228616906095827134656783175799181342752406608109373302654694002250944753408491232541448021449816936) (3703552450156198174678502189660538045649286471491940373634958421722851485186928212269402586217279593878324965777995096364477200357925697265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2014982104351358969541092120665484426108949799890608678743710903339732959156364340460837941999132019083760597898521286131412141476234383197273303841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3798631157923388062766643405929890578390408365703459918435560896008338272282519389701021416162550311003948332688498628978214246028329766893695677702355087900761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (313829759431 : Int) * (912703018504526829956664179481747395003783297075499881722963381327859666835441546276296192732331684168780213439620870926028550433440246561 : Int) * (3798631157923388062766643405929890578390408365703459918435560896008338272282519389701021416162550311003948332688498628978214246028329766893695677702355087900761 : Int) = (286433368729223196429784963602011791229548243456060133725186551750544516581094429532552688022888863018387365584469050966562242178764203355951955066791 : Int) * 1885193496121 * 2014982104351358969541092120665484426108949799890608678743710903339732959156364340460837941999132019083760597898521286131412141476234383197273303841 := rfl
  have hBridge32 : ((-q11EdgeS003G009082E0LogY) * q11EdgeS003G009082E0LogP6) = N3.frac (286433368729223196429784963602011791229548243456060133725186551750544516581094429532552688022888863018387365584469050966562242178764203355951955066791) (3798631157923388062766643405929890578390408365703459918435560896008338272282519389701021416162550311003948332688498628978214246028329766893695677702355087900761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1885193496121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-313829759431 : Int) * (-313829759431 : Int) * (3553954517816918842046641 : Int) = (98489117904519333443761 : Int) * 1885193496121 * 1885193496121 := rfl
  have hBridge37 : (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) = N3.frac (98489117904519333443761) (3553954517816918842046641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G009082E0LogY ^ 2) = (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogY) := pow_two q11EdgeS003G009082E0LogY
  have hBridge39 : (q11EdgeS003G009082E0LogY ^ 2) = N3.frac (98489117904519333443761) (3553954517816918842046641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3553954517816918842046641 - (98489117904519333443761 : Int) * 1) * (3553954517816918842046641 : Int) = (3455465399912399508602880 : Int) * 1 * 3553954517816918842046641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G009082E0LogY ^ 2)) = N3.frac (3455465399912399508602880) (3553954517816918842046641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3798631157923388062766643405929890578390408365703459918435560896008338272282519389701021416162550311003948332688498628978214246028329766893695677702355087900761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3553954517816918842046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3693361428073747293967108139796553242146483374097384000741147167062019198475215418563850850034730648279040418197811891277473528738470976130493875432014196244480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3455465399912399508602880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (286433368729223196429784963602011791229548243456060133725186551750544516581094429532552688022888863018387365584469050966562242178764203355951955066791 : Int) * 3553954517816918842046641 * (3693361428073747293967108139796553242146483374097384000741147167062019198475215418563850850034730648279040418197811891277473528738470976130493875432014196244480 : Int) = (286433368729223196429784963602011791229548243456060133725186551750544516581094429532552688022888863018387365584469050966562242178764203355951955066791 : Int) * 3798631157923388062766643405929890578390408365703459918435560896008338272282519389701021416162550311003948332688498628978214246028329766893695677702355087900761 * (3455465399912399508602880 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G009082E0LogY) * q11EdgeS003G009082E0LogP6) / ((1 : Rat) - (q11EdgeS003G009082E0LogY ^ 2))) = N3.frac (286433368729223196429784963602011791229548243456060133725186551750544516581094429532552688022888863018387365584469050966562242178764203355951955066791) (3693361428073747293967108139796553242146483374097384000741147167062019198475215418563850850034730648279040418197811891277473528738470976130493875432014196244480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3693361428073747293967108139796553242146483374097384000741147167062019198475215418563850850034730648279040418197811891277473528738470976130493875432014196244480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1846680714036873646983554069898276621073241687048692000370573583531009599237607709281925425017365324139520209098905945638736764369235488065246937716007098122240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (286433368729223196429784963602011791229548243456060133725186551750544516581094429532552688022888863018387365584469050966562242178764203355951955066791 : Int) * (1846680714036873646983554069898276621073241687048692000370573583531009599237607709281925425017365324139520209098905945638736764369235488065246937716007098122240 : Int) = (286433368729223196429784963602011791229548243456060133725186551750544516581094429532552688022888863018387365584469050966562242178764203355951955066791 : Int) * 1 * 3693361428073747293967108139796553242146483374097384000741147167062019198475215418563850850034730648279040418197811891277473528738470976130493875432014196244480 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G009082E0LogY) * q11EdgeS003G009082E0LogP6) / ((1 : Rat) - (q11EdgeS003G009082E0LogY ^ 2)))) = N3.frac (286433368729223196429784963602011791229548243456060133725186551750544516581094429532552688022888863018387365584469050966562242178764203355951955066791) (1846680714036873646983554069898276621073241687048692000370573583531009599237607709281925425017365324139520209098905945638736764369235488065246937716007098122240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G009082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G009082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G009082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G009082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((392840934173 : Int) * 1099511627776 - (785681868345 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G009082E0LogUp - q11EdgeS003G009082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (785681868345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (785681868345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (785681868345 : Int) = (1 : Int) * 1099511627776 * (785681868345 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G009082E0LogUp - q11EdgeS003G009082E0LogDown) / q11EdgeS003G009082E0LogDown) = N3.frac (1) (785681868345) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3703552450156198174678502189660538045649286471491940373634958421722851485186928212269402586217279593878324965777995096364477200357925697265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1846680714036873646983554069898276621073241687048692000370573583531009599237607709281925425017365324139520209098905945638736764369235488065246937716007098122240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (38780294994774346586654635467863809042538075428022532007782045254151201583989761894920433925364671806929924391077024858413472051753945249370185692036149060567040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1244650733475846703283304793526523575710228616906095827134656783175799181342752406608109373302654694002250944753408491232541448021449816936 : Int) * 1846680714036873646983554069898276621073241687048692000370573583531009599237607709281925425017365324139520209098905945638736764369235488065246937716007098122240 - (286433368729223196429784963602011791229548243456060133725186551750544516581094429532552688022888863018387365584469050966562242178764203355951955066791 : Int) * 3703552450156198174678502189660538045649286471491940373634958421722851485186928212269402586217279593878324965777995096364477200357925697265) * (38780294994774346586654635467863809042538075428022532007782045254151201583989761894920433925364671806929924391077024858413472051753945249370185692036149060567040 : Int) = (-13032871352988973479765978350961148306331739511118465951361859085330373211863892522334064165207458454168964379715566203251013630200852219680973034312167217379507 : Int) * 3703552450156198174678502189660538045649286471491940373634958421722851485186928212269402586217279593878324965777995096364477200357925697265 * 1846680714036873646983554069898276621073241687048692000370573583531009599237607709281925425017365324139520209098905945638736764369235488065246937716007098122240 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082E0LogY) * q11EdgeS003G009082E0LogP6) / ((1 : Rat) - (q11EdgeS003G009082E0LogY ^ 2))))) = N3.frac (-13032871352988973479765978350961148306331739511118465951361859085330373211863892522334064165207458454168964379715566203251013630200852219680973034312167217379507) (38780294994774346586654635467863809042538075428022532007782045254151201583989761894920433925364671806929924391077024858413472051753945249370185692036149060567040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G009082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (38780294994774346586654635467863809042538075428022532007782045254151201583989761894920433925364671806929924391077024858413472051753945249370185692036149060567040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3698377131917414339700187250887280372861678641130688858774380231299514921568847836963694946800677471821777762515737996903750615287203335701960152820219904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-13032871352988973479765978350961148306331739511118465951361859085330373211863892522334064165207458454168964379715566203251013630200852219680973034312167217379507 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 38780294994774346586654635467863809042538075428022532007782045254151201583989761894920433925364671806929924391077024858413472051753945249370185692036149060567040) * (3698377131917414339700187250887280372861678641130688858774380231299514921568847836963694946800677471821777762515737996903750615287203335701960152820219904000000000000000000000 : Int) = (6447647577070562227180028340067593980718669024332563652347852065558185915755900404035669741330646094744744814550905572980947365237973028370569616494049632635245819687522436029 : Int) * 38780294994774346586654635467863809042538075428022532007782045254151201583989761894920433925364671806929924391077024858413472051753945249370185692036149060567040 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082E0LogY) * q11EdgeS003G009082E0LogP6) / ((1 : Rat) - (q11EdgeS003G009082E0LogY ^ 2))))) + ((q11EdgeS003G009082E0LogK : Rat) * L2.lo)) = N3.frac (6447647577070562227180028340067593980718669024332563652347852065558185915755900404035669741330646094744744814550905572980947365237973028370569616494049632635245819687522436029) (3698377131917414339700187250887280372861678641130688858774380231299514921568847836963694946800677471821777762515737996903750615287203335701960152820219904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3703552450156198174678502189660538045649286471491940373634958421722851485186928212269402586217279593878324965777995096364477200357925697265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1846680714036873646983554069898276621073241687048692000370573583531009599237607709281925425017365324139520209098905945638736764369235488065246937716007098122240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7756058998954869317330927093572761808507615085604506401556409050830240316797952378984086785072934361385984878215404971682694410350789049874037138407229812113408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1244650733475846703283304793526523575710228616906095827134656783175799181342752406608109373302654694002250944753408491232541448021449816936 : Int) * 1846680714036873646983554069898276621073241687048692000370573583531009599237607709281925425017365324139520209098905945638736764369235488065246937716007098122240 + (286433368729223196429784963602011791229548243456060133725186551750544516581094429532552688022888863018387365584469050966562242178764203355951955066791 : Int) * 3703552450156198174678502189660538045649286471491940373634958421722851485186928212269402586217279593878324965777995096364477200357925697265) * (7756058998954869317330927093572761808507615085604506401556409050830240316797952378984086785072934361385984878215404971682694410350789049874037138407229812113408 : Int) = (-2606574268191754398627720820182035967009448855895487945241466693774507607668204565185619624968049111441526426588659369740662697921047609634575298672437020914857 : Int) * 3703552450156198174678502189660538045649286471491940373634958421722851485186928212269402586217279593878324965777995096364477200357925697265 * 1846680714036873646983554069898276621073241687048692000370573583531009599237607709281925425017365324139520209098905945638736764369235488065246937716007098122240 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082E0LogY) * q11EdgeS003G009082E0LogP6) / ((1 : Rat) - (q11EdgeS003G009082E0LogY ^ 2))))) = N3.frac (-2606574268191754398627720820182035967009448855895487945241466693774507607668204565185619624968049111441526426588659369740662697921047609634575298672437020914857) (7756058998954869317330927093572761808507615085604506401556409050830240316797952378984086785072934361385984878215404971682694410350789049874037138407229812113408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7756058998954869317330927093572761808507615085604506401556409050830240316797952378984086785072934361385984878215404971682694410350789049874037138407229812113408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (785681868345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (38780294994774346586654635467863809042538075428022532007782045254151201583989761894920433925364671806929924391077024858413472051753945249370185692036149060567040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2606574268191754398627720820182035967009448855895487945241466693774507607668204565185619624968049111441526426588659369740662697921047609634575298672437020914857 : Int) * 785681868345 + (1 : Int) * 7756058998954869317330927093572761808507615085604506401556409050830240316797952378984086785072934361385984878215404971682694410350789049874037138407229812113408) * (38780294994774346586654635467863809042538075428022532007782045254151201583989761894920433925364671806929924391077024858413472051753945249370185692036149060567040 : Int) = (-13032871340909413217586785500176890138949944419314484274533599665484900380543609828172774747988008120933561523625919087636563636482262868701982163989788741650253 : Int) * 7756058998954869317330927093572761808507615085604506401556409050830240316797952378984086785072934361385984878215404971682694410350789049874037138407229812113408 * 785681868345 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082E0LogY) * q11EdgeS003G009082E0LogP6) / ((1 : Rat) - (q11EdgeS003G009082E0LogY ^ 2))))) + ((q11EdgeS003G009082E0LogUp - q11EdgeS003G009082E0LogDown) / q11EdgeS003G009082E0LogDown)) = N3.frac (-13032871340909413217586785500176890138949944419314484274533599665484900380543609828172774747988008120933561523625919087636563636482262868701982163989788741650253) (38780294994774346586654635467863809042538075428022532007782045254151201583989761894920433925364671806929924391077024858413472051753945249370185692036149060567040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G009082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (38780294994774346586654635467863809042538075428022532007782045254151201583989761894920433925364671806929924391077024858413472051753945249370185692036149060567040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3698377131917414339700187250887280372861678641130688858774380231299514921568847836963694946800677471821777762515737996903750615287203335701960152820219904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13032871340909413217586785500176890138949944419314484274533599665484900380543609828172774747988008120933561523625919087636563636482262868701982163989788741650253 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 38780294994774346586654635467863809042538075428022532007782045254151201583989761894920433925364671806929924391077024858413472051753945249370185692036149060567040) * (3698377131917414339700187250887280372861678641130688858774380231299514921568847836963694946800677471821777762515737996903750615287203335701960152820219904000000000000000000000 : Int) = (6447647578222558864743307848254752680435404768637942862243546192271894834074041276030045258410134812674600557755569911191552964344935272934075865585926645982620216686510439491 : Int) * 38780294994774346586654635467863809042538075428022532007782045254151201583989761894920433925364671806929924391077024858413472051753945249370185692036149060567040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082E0LogY) * q11EdgeS003G009082E0LogP6) / ((1 : Rat) - (q11EdgeS003G009082E0LogY ^ 2))))) + ((q11EdgeS003G009082E0LogUp - q11EdgeS003G009082E0LogDown) / q11EdgeS003G009082E0LogDown)) + ((q11EdgeS003G009082E0LogK : Rat) * L2.hi)) = N3.frac (6447647578222558864743307848254752680435404768637942862243546192271894834074041276030045258410134812674600557755569911191552964344935272934075865585926645982620216686510439491) (3698377131917414339700187250887280372861678641130688858774380231299514921568847836963694946800677471821777762515737996903750615287203335701960152820219904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3698377131917414339700187250887280372861678641130688858774380231299514921568847836963694946800677471821777762515737996903750615287203335701960152820219904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1916857916303 : Int) * 3698377131917414339700187250887280372861678641130688858774380231299514921568847836963694946800677471821777762515737996903750615287203335701960152820219904000000000000000000000 ≤ (6447647577070562227180028340067593980718669024332563652347852065558185915755900404035669741330646094744744814550905572980947365237973028370569616494049632635245819687522436029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956081741019326910813396157657107979514055618843060210101507821289122199098358872730496961524971035542320973944932122399358056578881595998395649227248762527181314766619541504 rfl
  have hInt115 : (6447647577070562227180028340067593980718669024332563652347852065558185915755900404035669741330646094744744814550905572980947365237973028370569616494049632635245819687522436029 : Int) * 1099511627776 < ((1916857916303 : Int)+1) * 3698377131917414339700187250887280372861678641130688858774380231299514921568847836963694946800677471821777762515737996903750615287203335701960152820219904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2742295390898087428886791093230172393347623022287628648672872410010392722470488964233197985275706436279456788570805874504392558708321739703564503592971141472818685233380458495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082E0LogY) * q11EdgeS003G009082E0LogP6) / ((1 : Rat) - (q11EdgeS003G009082E0LogY ^ 2))))) + ((q11EdgeS003G009082E0LogK : Rat) * L2.lo))) = N3.frac (1916857916303) 1099511627776 := root129_rdn_cert (1916857916303 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3698377131917414339700187250887280372861678641130688858774380231299514921568847836963694946800677471821777762515737996903750615287203335701960152820219904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1916857916646 : Int)-1) * 3698377131917414339700187250887280372861678641130688858774380231299514921568847836963694946800677471821777762515737996903750615287203335701960152820219904000000000000000000000 < (6447647578222558864743307848254752680435404768637942862243546192271894834074041276030045258410134812674600557755569911191552964344935272934075865585926645982620216686510439491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2744800784943780985076937140194928791270377857510886945656367031082313419164274931817154988576280872317063415203294562152397082950703330885840109480943374590930425966562902015 rfl
  have hInt119 : (6447647578222558864743307848254752680435404768637942862243546192271894834074041276030045258410134812674600557755569911191552964344935272934075865585926645982620216686510439491 : Int) * 1099511627776 ≤ (1916857916646 : Int) * 3698377131917414339700187250887280372861678641130688858774380231299514921568847836963694946800677471821777762515737996903750615287203335701960152820219904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 953576346973633354623250110692351581591300783619801913118013200217201502404572905146539958224396599504714347312443434751353532336500004816120043339276529409069574033437097984 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082E0LogY) * q11EdgeS003G009082E0LogP6) / ((1 : Rat) - (q11EdgeS003G009082E0LogY ^ 2))))) + ((q11EdgeS003G009082E0LogUp - q11EdgeS003G009082E0LogDown) / q11EdgeS003G009082E0LogDown)) + ((q11EdgeS003G009082E0LogK : Rat) * L2.hi))) = N3.frac (1916857916646) 1099511627776 := root129_rup_cert (1916857916646 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G009082E0LogPositive.lo = N3.frac (1916857916303) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G009082E0LogPositive.hi = N3.frac (958428958323) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1916857916303 : Int) * 1099511627776 = (1916857916303 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082E0LogY) * q11EdgeS003G009082E0LogP6) / ((1 : Rat) - (q11EdgeS003G009082E0LogY ^ 2))))) + ((q11EdgeS003G009082E0LogK : Rat) * L2.lo))) = q11EdgeS003G009082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1916857916646 : Int) * 549755813888 = (958428958323 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G009082E0LogY * q11EdgeS003G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082E0LogY) * q11EdgeS003G009082E0LogP6) / ((1 : Rat) - (q11EdgeS003G009082E0LogY ^ 2))))) + ((q11EdgeS003G009082E0LogUp - q11EdgeS003G009082E0LogDown) / q11EdgeS003G009082E0LogDown)) + ((q11EdgeS003G009082E0LogK : Rat) * L2.hi))) = q11EdgeS003G009082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G009082E0LogValue : QI := ⟨((1916857916303 : Rat) / 1099511627776), ((958428958323 : Rat) / 549755813888)⟩
theorem q11EdgeS003G009082E0LogValue_exact : logI q11EdgeS003G009082E0LogArgument = q11EdgeS003G009082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G009082E0LogArgument q11EdgeS003G009082E0LogK q11EdgeS003G009082E0LogPositive q11EdgeS003G009082E0LogValue q11EdgeS003G009082E0LogK_exact q11EdgeS003G009082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082E0LogArgument = N3.frac (145971492694773834859664137128736563848148641) (25534723405234863247855550288765616025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25534723405234863247855550288765616025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25534723405234863247855550288765616024999999 rfl
  have hInt7 : (0 : Int) * 25534723405234863247855550288765616025000000 < (145971492694773834859664137128736563848148641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145971492694773834859664137128736563848148640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G009082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082E0LogPositive.lo = N3.frac (1916857916303) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G009082E0LogPositive.hi = N3.frac (958428958323) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G009082E0LogValue.lo = N3.frac (1916857916303) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G009082E0LogValue.hi = N3.frac (958428958323) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1916857916303 : Int) * 1099511627776 = (1916857916303 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G009082E0LogPositive.lo = q11EdgeS003G009082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (958428958323 : Int) * 549755813888 = (958428958323 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G009082E0LogPositive.hi = q11EdgeS003G009082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G009082E0AtanMagnitude : Rat := ((12024010947766020327121 : Rat) / 1180954454150000000000)
def q11EdgeS003G009082E0AtanReduced : Rat := ((1180954454150000000000 : Rat) / 12024010947766020327121)
def q11EdgeS003G009082E0AtanRatio : Rat := ((1180954454150000000000 : Rat) / 12024010947766020327121)
def q11EdgeS003G009082E0AtanDown : Rat := ((26997504407 : Rat) / 274877906944)
def q11EdgeS003G009082E0AtanUp : Rat := ((107990017629 : Rat) / 1099511627776)
def q11EdgeS003G009082E0AtanIndex : Nat := 0
theorem q11EdgeS003G009082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G009082E0AtanArgument = q11EdgeS003G009082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G009082E0AtanArgument = N3.frac (12024010947766020327121) (1180954454150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (0 : Int) * 1180954454150000000000 ≤ (12024010947766020327121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12024010947766020327121 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G009082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G009082E0AtanMagnitude = N3.frac (12024010947766020327121) (1180954454150000000000) := rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12024010947766020327121 : Int) * 1180954454150000000000 = (12024010947766020327121 : Int) * 1180954454150000000000 := rfl
  have hBridge11 : q11EdgeS003G009082E0AtanArgument = q11EdgeS003G009082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G009082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G009082E0AtanMagnitude = q11EdgeS003G009082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G009082E0AtanMagnitude = N3.frac (12024010947766020327121) (1180954454150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (1 : Int) * 1180954454150000000000 < (12024010947766020327121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10843056493616020327120 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G009082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12024010947766020327121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12024010947766020327121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1180954454150000000000 * (12024010947766020327121 : Int) = (1180954454150000000000 : Int) * 1 * (12024010947766020327121 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G009082E0AtanMagnitude) = N3.frac (1180954454150000000000) (12024010947766020327121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G009082E0AtanReduced = N3.frac (1180954454150000000000) (12024010947766020327121) := rfl
  have hInt14 : (12024010947766020327121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12024010947766020327121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1180954454150000000000 : Int) * 12024010947766020327121 = (1180954454150000000000 : Int) * 12024010947766020327121 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G009082E0AtanMagnitude) = q11EdgeS003G009082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G009082E0AtanIndex_exact : atIdx q11EdgeS003G009082E0AtanReduced = q11EdgeS003G009082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G009082E0AtanReduced = N3.frac (1180954454150000000000) (12024010947766020327121) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12024010947766020327121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12024010947766020327120 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1180954454150000000000 : Int) * 8 < (1 : Int) * 12024010947766020327121 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2576375314566020327120 rfl
  have hBridge13 : q11EdgeS003G009082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G009082E0AtanIndex]
theorem q11EdgeS003G009082E0AtanRatio_exact : (q11EdgeS003G009082E0AtanReduced - (q11EdgeS003G009082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G009082E0AtanReduced * ((q11EdgeS003G009082E0AtanIndex : Rat) / 4)) = q11EdgeS003G009082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G009082E0AtanReduced = N3.frac (1180954454150000000000) (12024010947766020327121) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G009082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G009082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G009082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G009082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12024010947766020327121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12024010947766020327121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1180954454150000000000 : Int) * 1 - (0 : Int) * 12024010947766020327121) * (12024010947766020327121 : Int) = (1180954454150000000000 : Int) * 12024010947766020327121 * 1 := rfl
  have hBridge16 : (q11EdgeS003G009082E0AtanReduced - ((q11EdgeS003G009082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1180954454150000000000) (12024010947766020327121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12024010947766020327121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1180954454150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12024010947766020327121 * 1 := rfl
  have hBridge22 : (q11EdgeS003G009082E0AtanReduced * ((q11EdgeS003G009082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G009082E0AtanReduced * ((q11EdgeS003G009082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12024010947766020327121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12024010947766020327121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1180954454150000000000 : Int) * 1 * (12024010947766020327121 : Int) = (1180954454150000000000 : Int) * 12024010947766020327121 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082E0AtanReduced - ((q11EdgeS003G009082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082E0AtanReduced * ((q11EdgeS003G009082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1180954454150000000000) (12024010947766020327121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G009082E0AtanRatio = N3.frac (1180954454150000000000) (12024010947766020327121) := rfl
  have hInt35 : (12024010947766020327121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12024010947766020327121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1180954454150000000000 : Int) * 12024010947766020327121 = (1180954454150000000000 : Int) * 12024010947766020327121 := rfl
  have hBridge38 : ((q11EdgeS003G009082E0AtanReduced - ((q11EdgeS003G009082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082E0AtanReduced * ((q11EdgeS003G009082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G009082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G009082E0AtanDown_exact : rdn q11EdgeS003G009082E0AtanRatio = q11EdgeS003G009082E0AtanDown := by
  have hBridge1 : q11EdgeS003G009082E0AtanRatio = N3.frac (1180954454150000000000) (12024010947766020327121) := rfl
  have hInt2 : 0 < (12024010947766020327121 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (107990017628 : Int) * 12024010947766020327121 ≤ (1180954454150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3266536125196883511012 rfl
  have hInt4 : (1180954454150000000000 : Int) * 1099511627776 < ((107990017628 : Int)+1) * 12024010947766020327121 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8757474822569136816108 rfl
  have hBridge5 : (rdn q11EdgeS003G009082E0AtanRatio) = N3.frac (107990017628) 1099511627776 := root129_rdn_cert (107990017628 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082E0AtanDown = N3.frac (26997504407) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107990017628 : Int) * 274877906944 = (26997504407 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G009082E0AtanRatio) = q11EdgeS003G009082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G009082E0AtanUp_exact : rup q11EdgeS003G009082E0AtanRatio = q11EdgeS003G009082E0AtanUp := by
  have hBridge1 : q11EdgeS003G009082E0AtanRatio = N3.frac (1180954454150000000000) (12024010947766020327121) := rfl
  have hInt2 : 0 < (12024010947766020327121 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((107990017629 : Int)-1) * 12024010947766020327121 < (1180954454150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3266536125196883511011 rfl
  have hInt4 : (1180954454150000000000 : Int) * 1099511627776 ≤ (107990017629 : Int) * 12024010947766020327121 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8757474822569136816109 rfl
  have hBridge5 : (rup q11EdgeS003G009082E0AtanRatio) = N3.frac (107990017629) 1099511627776 := root129_rup_cert (107990017629 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082E0AtanUp = N3.frac (107990017629) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107990017629 : Int) * 1099511627776 = (107990017629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G009082E0AtanRatio) = q11EdgeS003G009082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G009082E0AtanH0 : Rat := ((8505716973856545355651796834614218742615638145687840608435660242741469346168762139519453611923309932604327733768236373 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G009082E0AtanH1 : Rat := ((37428033874564139384689211782503367703885544991706363373644749967446005231486873518289441023483 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G009082E0AtanH2 : Rat := ((296887483409771824689552088888200445380401641264255827564165519196822453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G009082E0AtanH3 : Rat := ((560983049156532564485615645254775750989015857439 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G009082E0AtanH4 : Rat := ((824576713787203697815655 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G009082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082E0AtanP1 : Rat := ((728865244205984421649 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G009082E0AtanP2 : Rat := ((531244544211449307533224116674073019879201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G009082E0AtanP3 : Rat := ((387205684449774887322416430282645408633478515823056097829222449 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G009082E0AtanP4 : Rat := ((282220765754430517963917631080921425314025869103241987070863196151697706528632398401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G009082E0AtanP5 : Rat := ((205700907351602924768081482775850856694812988217568898952505427731412300921739140595630150887553737383249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G009082E0AtanP6 : Rat := ((149928242070218641985695814106752453657363896011729713698038594026321745626713152529913061747250845368233064525052975925557601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G009082E0AtanH6_exact : hsum (-q11EdgeS003G009082E0AtanDown ^ 2) 6 0 = q11EdgeS003G009082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G009082E0AtanDown = N3.frac (26997504407) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26997504407 : Int) * (26997504407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (728865244205984421649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E0AtanDown ^ 2) = (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) := pow_two q11EdgeS003G009082E0AtanDown
  have hBridge8 : (q11EdgeS003G009082E0AtanDown ^ 2) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082E0AtanDown ^ 2)) = N3.frac (-728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G009082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G009082E0AtanH5_exact : hsum (-q11EdgeS003G009082E0AtanDown ^ 2) 5 1 = q11EdgeS003G009082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G009082E0AtanDown = N3.frac (26997504407) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26997504407 : Int) * (26997504407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (728865244205984421649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E0AtanDown ^ 2) = (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) := pow_two q11EdgeS003G009082E0AtanDown
  have hBridge8 : (q11EdgeS003G009082E0AtanDown ^ 2) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082E0AtanDown ^ 2)) = N3.frac (-728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-728865244205984421649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082E0AtanDown ^ 2)) * q11EdgeS003G009082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082E0AtanDown ^ 2)) * q11EdgeS003G009082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082E0AtanDown ^ 2)) * q11EdgeS003G009082E0AtanH6)) = q11EdgeS003G009082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082E0AtanDown ^ 2) 5 0 q11EdgeS003G009082E0AtanH6 q11EdgeS003G009082E0AtanH5 q11EdgeS003G009082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0e948612624a7cc4 : q11EdgeS003G009082E0AtanH4 = N3.frac (824576713787203697815655) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G009082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E0AtanH4_exact : hsum (-q11EdgeS003G009082E0AtanDown ^ 2) 4 2 = q11EdgeS003G009082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G009082E0AtanDown = N3.frac (26997504407) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26997504407 : Int) * (26997504407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (728865244205984421649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E0AtanDown ^ 2) = (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) := pow_two q11EdgeS003G009082E0AtanDown
  have hBridge8 : (q11EdgeS003G009082E0AtanDown ^ 2) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082E0AtanDown ^ 2)) = N3.frac (-728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082E0AtanH4 = N3.frac (824576713787203697815655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0e948612624a7cc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-728865244205984421649 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-728865244205984421649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082E0AtanDown ^ 2)) * q11EdgeS003G009082E0AtanH5) = N3.frac (-728865244205984421649) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-728865244205984421649 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824576713787203697815655 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082E0AtanDown ^ 2)) * q11EdgeS003G009082E0AtanH5)) = N3.frac (824576713787203697815655) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824576713787203697815655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824576713787203697815655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082E0AtanDown ^ 2)) * q11EdgeS003G009082E0AtanH5)) = q11EdgeS003G009082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082E0AtanDown ^ 2) 4 1 q11EdgeS003G009082E0AtanH5 q11EdgeS003G009082E0AtanH4 q11EdgeS003G009082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_16c2d8711e054ee1 : q11EdgeS003G009082E0AtanH3 = N3.frac (560983049156532564485615645254775750989015857439) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G009082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E0AtanH3_exact : hsum (-q11EdgeS003G009082E0AtanDown ^ 2) 3 3 = q11EdgeS003G009082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G009082E0AtanDown = N3.frac (26997504407) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26997504407 : Int) * (26997504407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (728865244205984421649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E0AtanDown ^ 2) = (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) := pow_two q11EdgeS003G009082E0AtanDown
  have hBridge8 : (q11EdgeS003G009082E0AtanDown ^ 2) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082E0AtanDown ^ 2)) = N3.frac (-728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082E0AtanH3 = N3.frac (560983049156532564485615645254775750989015857439) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_16c2d8711e054ee1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082E0AtanH4 = N3.frac (824576713787203697815655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0e948612624a7cc4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-728865244205984421649 : Int) * (824576713787203697815655 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-601005307861078344780799806746331859793115095 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082E0AtanDown ^ 2)) * q11EdgeS003G009082E0AtanH4) = N3.frac (-601005307861078344780799806746331859793115095) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-601005307861078344780799806746331859793115095 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560983049156532564485615645254775750989015857439 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082E0AtanDown ^ 2)) * q11EdgeS003G009082E0AtanH4)) = N3.frac (560983049156532564485615645254775750989015857439) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560983049156532564485615645254775750989015857439 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560983049156532564485615645254775750989015857439 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082E0AtanDown ^ 2)) * q11EdgeS003G009082E0AtanH4)) = q11EdgeS003G009082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082E0AtanDown ^ 2) 3 2 q11EdgeS003G009082E0AtanH4 q11EdgeS003G009082E0AtanH3 q11EdgeS003G009082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9d864d26f21a488b : q11EdgeS003G009082E0AtanH2 = N3.frac (296887483409771824689552088888200445380401641264255827564165519196822453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G009082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E0AtanH2_exact : hsum (-q11EdgeS003G009082E0AtanDown ^ 2) 2 4 = q11EdgeS003G009082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G009082E0AtanDown = N3.frac (26997504407) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26997504407 : Int) * (26997504407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (728865244205984421649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E0AtanDown ^ 2) = (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) := pow_two q11EdgeS003G009082E0AtanDown
  have hBridge8 : (q11EdgeS003G009082E0AtanDown ^ 2) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082E0AtanDown ^ 2)) = N3.frac (-728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082E0AtanH2 = N3.frac (296887483409771824689552088888200445380401641264255827564165519196822453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9d864d26f21a488b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082E0AtanH3 = N3.frac (560983049156532564485615645254775750989015857439) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_16c2d8711e054ee1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-728865244205984421649 : Int) * (560983049156532564485615645254775750989015857439 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-408881047118893870743154879334643905777403218574808021262262249296911 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082E0AtanDown ^ 2)) * q11EdgeS003G009082E0AtanH3) = N3.frac (-408881047118893870743154879334643905777403218574808021262262249296911) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-408881047118893870743154879334643905777403218574808021262262249296911 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296887483409771824689552088888200445380401641264255827564165519196822453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082E0AtanDown ^ 2)) * q11EdgeS003G009082E0AtanH3)) = N3.frac (296887483409771824689552088888200445380401641264255827564165519196822453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296887483409771824689552088888200445380401641264255827564165519196822453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296887483409771824689552088888200445380401641264255827564165519196822453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082E0AtanDown ^ 2)) * q11EdgeS003G009082E0AtanH3)) = q11EdgeS003G009082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082E0AtanDown ^ 2) 2 3 q11EdgeS003G009082E0AtanH3 q11EdgeS003G009082E0AtanH2 q11EdgeS003G009082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b12f521319ca89bb : q11EdgeS003G009082E0AtanH1 = N3.frac (37428033874564139384689211782503367703885544991706363373644749967446005231486873518289441023483) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G009082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E0AtanH1_exact : hsum (-q11EdgeS003G009082E0AtanDown ^ 2) 1 5 = q11EdgeS003G009082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G009082E0AtanDown = N3.frac (26997504407) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26997504407 : Int) * (26997504407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (728865244205984421649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E0AtanDown ^ 2) = (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) := pow_two q11EdgeS003G009082E0AtanDown
  have hBridge8 : (q11EdgeS003G009082E0AtanDown ^ 2) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082E0AtanDown ^ 2)) = N3.frac (-728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082E0AtanH1 = N3.frac (37428033874564139384689211782503367703885544991706363373644749967446005231486873518289441023483) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b12f521319ca89bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082E0AtanH2 = N3.frac (296887483409771824689552088888200445380401641264255827564165519196822453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9d864d26f21a488b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-728865244205984421649 : Int) * (296887483409771824689552088888200445380401641264255827564165519196822453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-216390968097163489551664539301940712345590923240138538111125536622961188139588811979742484997 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082E0AtanDown ^ 2)) * q11EdgeS003G009082E0AtanH2) = N3.frac (-216390968097163489551664539301940712345590923240138538111125536622961188139588811979742484997) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-216390968097163489551664539301940712345590923240138538111125536622961188139588811979742484997 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37428033874564139384689211782503367703885544991706363373644749967446005231486873518289441023483 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082E0AtanDown ^ 2)) * q11EdgeS003G009082E0AtanH2)) = N3.frac (37428033874564139384689211782503367703885544991706363373644749967446005231486873518289441023483) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37428033874564139384689211782503367703885544991706363373644749967446005231486873518289441023483 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37428033874564139384689211782503367703885544991706363373644749967446005231486873518289441023483 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082E0AtanDown ^ 2)) * q11EdgeS003G009082E0AtanH2)) = q11EdgeS003G009082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082E0AtanDown ^ 2) 1 4 q11EdgeS003G009082E0AtanH2 q11EdgeS003G009082E0AtanH1 q11EdgeS003G009082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7be15f28e96f68b5 : q11EdgeS003G009082E0AtanH0 = N3.frac (8505716973856545355651796834614218742615638145687840608435660242741469346168762139519453611923309932604327733768236373) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G009082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E0AtanH0_exact : hsum (-q11EdgeS003G009082E0AtanDown ^ 2) 0 6 = q11EdgeS003G009082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G009082E0AtanDown = N3.frac (26997504407) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26997504407 : Int) * (26997504407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (728865244205984421649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E0AtanDown ^ 2) = (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) := pow_two q11EdgeS003G009082E0AtanDown
  have hBridge8 : (q11EdgeS003G009082E0AtanDown ^ 2) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082E0AtanDown ^ 2)) = N3.frac (-728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082E0AtanH0 = N3.frac (8505716973856545355651796834614218742615638145687840608435660242741469346168762139519453611923309932604327733768236373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7be15f28e96f68b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082E0AtanH1 = N3.frac (37428033874564139384689211782503367703885544991706363373644749967446005231486873518289441023483) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b12f521319ca89bb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-728865244205984421649 : Int) * (37428033874564139384689211782503367703885544991706363373644749967446005231486873518289441023483 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-27279993050134048757382787073132622046942890072332685591892047615494774971102533514948423900204610857857640382583467 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082E0AtanDown ^ 2)) * q11EdgeS003G009082E0AtanH1) = N3.frac (-27279993050134048757382787073132622046942890072332685591892047615494774971102533514948423900204610857857640382583467) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-27279993050134048757382787073132622046942890072332685591892047615494774971102533514948423900204610857857640382583467 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8505716973856545355651796834614218742615638145687840608435660242741469346168762139519453611923309932604327733768236373 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082E0AtanDown ^ 2)) * q11EdgeS003G009082E0AtanH1)) = N3.frac (8505716973856545355651796834614218742615638145687840608435660242741469346168762139519453611923309932604327733768236373) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8505716973856545355651796834614218742615638145687840608435660242741469346168762139519453611923309932604327733768236373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8505716973856545355651796834614218742615638145687840608435660242741469346168762139519453611923309932604327733768236373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082E0AtanDown ^ 2)) * q11EdgeS003G009082E0AtanH1)) = q11EdgeS003G009082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082E0AtanDown ^ 2) 0 5 q11EdgeS003G009082E0AtanH1 q11EdgeS003G009082E0AtanH0 q11EdgeS003G009082E0AtanH1_exact hBridge33
theorem q11EdgeS003G009082E0AtanP0_exact : (q11EdgeS003G009082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G009082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G009082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a0a2b19fc434f96b : q11EdgeS003G009082E0AtanP1 = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G009082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E0AtanP1_exact : (q11EdgeS003G009082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G009082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G009082E0AtanP1 = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a0a2b19fc434f96b
  have hBridge2 : q11EdgeS003G009082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082E0AtanDown = N3.frac (26997504407) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26997504407 : Int) * (26997504407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (728865244205984421649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E0AtanDown ^ 2) = (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) := pow_two q11EdgeS003G009082E0AtanDown
  have hBridge10 : (q11EdgeS003G009082E0AtanDown ^ 2) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (728865244205984421649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (728865244205984421649 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082E0AtanP0 * (q11EdgeS003G009082E0AtanDown ^ 2)) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (728865244205984421649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (728865244205984421649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082E0AtanP0 * (q11EdgeS003G009082E0AtanDown ^ 2)) = q11EdgeS003G009082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E0AtanDown ^ 2) 0 q11EdgeS003G009082E0AtanP0 q11EdgeS003G009082E0AtanP1 q11EdgeS003G009082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7e588955b9dd61eb : q11EdgeS003G009082E0AtanP2 = N3.frac (531244544211449307533224116674073019879201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G009082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E0AtanP2_exact : (q11EdgeS003G009082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G009082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G009082E0AtanP2 = N3.frac (531244544211449307533224116674073019879201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7e588955b9dd61eb
  have hBridge2 : q11EdgeS003G009082E0AtanP1 = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a0a2b19fc434f96b
  have hBridge3 : q11EdgeS003G009082E0AtanDown = N3.frac (26997504407) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26997504407 : Int) * (26997504407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (728865244205984421649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E0AtanDown ^ 2) = (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) := pow_two q11EdgeS003G009082E0AtanDown
  have hBridge10 : (q11EdgeS003G009082E0AtanDown ^ 2) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (728865244205984421649 : Int) * (728865244205984421649 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (531244544211449307533224116674073019879201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082E0AtanP1 * (q11EdgeS003G009082E0AtanDown ^ 2)) = N3.frac (531244544211449307533224116674073019879201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (531244544211449307533224116674073019879201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (531244544211449307533224116674073019879201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082E0AtanP1 * (q11EdgeS003G009082E0AtanDown ^ 2)) = q11EdgeS003G009082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E0AtanDown ^ 2) 1 q11EdgeS003G009082E0AtanP1 q11EdgeS003G009082E0AtanP2 q11EdgeS003G009082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4fe492bb727f46db : q11EdgeS003G009082E0AtanP3 = N3.frac (387205684449774887322416430282645408633478515823056097829222449) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G009082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E0AtanP3_exact : (q11EdgeS003G009082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G009082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G009082E0AtanP3 = N3.frac (387205684449774887322416430282645408633478515823056097829222449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4fe492bb727f46db
  have hBridge2 : q11EdgeS003G009082E0AtanP2 = N3.frac (531244544211449307533224116674073019879201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7e588955b9dd61eb
  have hBridge3 : q11EdgeS003G009082E0AtanDown = N3.frac (26997504407) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26997504407 : Int) * (26997504407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (728865244205984421649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E0AtanDown ^ 2) = (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) := pow_two q11EdgeS003G009082E0AtanDown
  have hBridge10 : (q11EdgeS003G009082E0AtanDown ^ 2) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (531244544211449307533224116674073019879201 : Int) * (728865244205984421649 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (387205684449774887322416430282645408633478515823056097829222449 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082E0AtanP2 * (q11EdgeS003G009082E0AtanDown ^ 2)) = N3.frac (387205684449774887322416430282645408633478515823056097829222449) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (387205684449774887322416430282645408633478515823056097829222449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (387205684449774887322416430282645408633478515823056097829222449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082E0AtanP2 * (q11EdgeS003G009082E0AtanDown ^ 2)) = q11EdgeS003G009082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E0AtanDown ^ 2) 2 q11EdgeS003G009082E0AtanP2 q11EdgeS003G009082E0AtanP3 q11EdgeS003G009082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_67a5665aaa8198ac : q11EdgeS003G009082E0AtanP4 = N3.frac (282220765754430517963917631080921425314025869103241987070863196151697706528632398401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G009082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E0AtanP4_exact : (q11EdgeS003G009082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G009082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G009082E0AtanP4 = N3.frac (282220765754430517963917631080921425314025869103241987070863196151697706528632398401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_67a5665aaa8198ac
  have hBridge2 : q11EdgeS003G009082E0AtanP3 = N3.frac (387205684449774887322416430282645408633478515823056097829222449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4fe492bb727f46db
  have hBridge3 : q11EdgeS003G009082E0AtanDown = N3.frac (26997504407) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26997504407 : Int) * (26997504407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (728865244205984421649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E0AtanDown ^ 2) = (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) := pow_two q11EdgeS003G009082E0AtanDown
  have hBridge10 : (q11EdgeS003G009082E0AtanDown ^ 2) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (387205684449774887322416430282645408633478515823056097829222449 : Int) * (728865244205984421649 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (282220765754430517963917631080921425314025869103241987070863196151697706528632398401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082E0AtanP3 * (q11EdgeS003G009082E0AtanDown ^ 2)) = N3.frac (282220765754430517963917631080921425314025869103241987070863196151697706528632398401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (282220765754430517963917631080921425314025869103241987070863196151697706528632398401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (282220765754430517963917631080921425314025869103241987070863196151697706528632398401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082E0AtanP3 * (q11EdgeS003G009082E0AtanDown ^ 2)) = q11EdgeS003G009082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E0AtanDown ^ 2) 3 q11EdgeS003G009082E0AtanP3 q11EdgeS003G009082E0AtanP4 q11EdgeS003G009082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5ae88887c3245dc4 : q11EdgeS003G009082E0AtanP5 = N3.frac (205700907351602924768081482775850856694812988217568898952505427731412300921739140595630150887553737383249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G009082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E0AtanP5_exact : (q11EdgeS003G009082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G009082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G009082E0AtanP5 = N3.frac (205700907351602924768081482775850856694812988217568898952505427731412300921739140595630150887553737383249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5ae88887c3245dc4
  have hBridge2 : q11EdgeS003G009082E0AtanP4 = N3.frac (282220765754430517963917631080921425314025869103241987070863196151697706528632398401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_67a5665aaa8198ac
  have hBridge3 : q11EdgeS003G009082E0AtanDown = N3.frac (26997504407) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26997504407 : Int) * (26997504407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (728865244205984421649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E0AtanDown ^ 2) = (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) := pow_two q11EdgeS003G009082E0AtanDown
  have hBridge10 : (q11EdgeS003G009082E0AtanDown ^ 2) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (282220765754430517963917631080921425314025869103241987070863196151697706528632398401 : Int) * (728865244205984421649 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (205700907351602924768081482775850856694812988217568898952505427731412300921739140595630150887553737383249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082E0AtanP4 * (q11EdgeS003G009082E0AtanDown ^ 2)) = N3.frac (205700907351602924768081482775850856694812988217568898952505427731412300921739140595630150887553737383249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205700907351602924768081482775850856694812988217568898952505427731412300921739140595630150887553737383249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (205700907351602924768081482775850856694812988217568898952505427731412300921739140595630150887553737383249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082E0AtanP4 * (q11EdgeS003G009082E0AtanDown ^ 2)) = q11EdgeS003G009082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E0AtanDown ^ 2) 4 q11EdgeS003G009082E0AtanP4 q11EdgeS003G009082E0AtanP5 q11EdgeS003G009082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5f69d26aa49dd9a1 : q11EdgeS003G009082E0AtanP6 = N3.frac (149928242070218641985695814106752453657363896011729713698038594026321745626713152529913061747250845368233064525052975925557601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G009082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E0AtanP6_exact : (q11EdgeS003G009082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G009082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G009082E0AtanP6 = N3.frac (149928242070218641985695814106752453657363896011729713698038594026321745626713152529913061747250845368233064525052975925557601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5f69d26aa49dd9a1
  have hBridge2 : q11EdgeS003G009082E0AtanP5 = N3.frac (205700907351602924768081482775850856694812988217568898952505427731412300921739140595630150887553737383249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5ae88887c3245dc4
  have hBridge3 : q11EdgeS003G009082E0AtanDown = N3.frac (26997504407) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26997504407 : Int) * (26997504407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (728865244205984421649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E0AtanDown ^ 2) = (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanDown) := pow_two q11EdgeS003G009082E0AtanDown
  have hBridge10 : (q11EdgeS003G009082E0AtanDown ^ 2) = N3.frac (728865244205984421649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (205700907351602924768081482775850856694812988217568898952505427731412300921739140595630150887553737383249 : Int) * (728865244205984421649 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (149928242070218641985695814106752453657363896011729713698038594026321745626713152529913061747250845368233064525052975925557601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082E0AtanP5 * (q11EdgeS003G009082E0AtanDown ^ 2)) = N3.frac (149928242070218641985695814106752453657363896011729713698038594026321745626713152529913061747250845368233064525052975925557601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149928242070218641985695814106752453657363896011729713698038594026321745626713152529913061747250845368233064525052975925557601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (149928242070218641985695814106752453657363896011729713698038594026321745626713152529913061747250845368233064525052975925557601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082E0AtanP5 * (q11EdgeS003G009082E0AtanDown ^ 2)) = q11EdgeS003G009082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E0AtanDown ^ 2) 5 q11EdgeS003G009082E0AtanP5 q11EdgeS003G009082E0AtanP6 q11EdgeS003G009082E0AtanP5_exact hBridge19
def q11EdgeS003G009082E0AtanSeries : QI := ⟨((225557655125429895215621901839336050317645948185198605112278662979554066101776577242104092717290416433967558252949453872569488515610838850131551475752593 : Rat) / (45045 * 2 ^ 494)), ((225557655127553334517565070751754789216278216616999014841377433452476310188492166850067236173183619844460321456811750930400176509892515916696575939158383 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G009082E0AtanShifted : QI := ⟨((225557655125429895215621901839336050317645948185198605112278662979554066101776577242104092717290416433967558252949453872569488515610838850131551475752593 : Rat) / (45045 * 2 ^ 494)), ((225557655127553334517565070751754789216278216616999014841377433452476310188492166850067236173183619844460321456811750930400176509892515916696575939158383 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G009082E0AtanPositive : QI := ⟨((64724099593294130531133866831821703332499421321103372761317988492777254488999699904823826659296489311701449062449508572982752578843891601384418266916278877685919164813 : Rat) / (859165191650390625 * 2 ^ 494)), ((64724099593334631921847800600707496971380325587074324748143548381583321266932693088343992613967516925846466135482152599111841125199454124169251138551095285143043135091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS003G009082E0AtanValue : QI := ⟨((809732026329 : Rat) / 549755813888), ((404866013165 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_27f2b133929361cf : q11EdgeS003G009082E0AtanSeries.lo = N3.frac (225557655125429895215621901839336050317645948185198605112278662979554066101776577242104092717290416433967558252949453872569488515610838850131551475752593) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G009082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6469967645112cab : q11EdgeS003G009082E0AtanSeries.hi = N3.frac (225557655127553334517565070751754789216278216616999014841377433452476310188492166850067236173183619844460321456811750930400176509892515916696575939158383) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G009082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E0AtanSeries_exact : atser q11EdgeS003G009082E0AtanRatio = q11EdgeS003G009082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G009082E0AtanRatio q11EdgeS003G009082E0AtanDown q11EdgeS003G009082E0AtanUp q11EdgeS003G009082E0AtanH0 q11EdgeS003G009082E0AtanP6 q11EdgeS003G009082E0AtanSeries
    q11EdgeS003G009082E0AtanDown_exact q11EdgeS003G009082E0AtanUp_exact q11EdgeS003G009082E0AtanH0_exact q11EdgeS003G009082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082E0AtanDown = N3.frac (26997504407) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G009082E0AtanUp = N3.frac (107990017629) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G009082E0AtanH0 = N3.frac (8505716973856545355651796834614218742615638145687840608435660242741469346168762139519453611923309932604327733768236373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7be15f28e96f68b5
  have hBridge7 : q11EdgeS003G009082E0AtanP6 = N3.frac (149928242070218641985695814106752453657363896011729713698038594026321745626713152529913061747250845368233064525052975925557601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5f69d26aa49dd9a1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (26997504407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26997504407 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G009082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (26997504407 : Int) * (8505716973856545355651796834614218742615638145687840608435660242741469346168762139519453611923309932604327733768236373 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (229633131486386787025004767399966020648627689545324784872555298779367508434846564427411197750131627651512210979680284196685195811 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanH0) = N3.frac (229633131486386787025004767399966020648627689545324784872555298779367508434846564427411197750131627651512210979680284196685195811) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26997504407 : Int) * (149928242070218641985695814106752453657363896011729713698038594026321745626713152529913061747250845368233064525052975925557601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4047688376024490590462377972308502136072745050579362669255645209481705201557121312351191083848267817963347697318233079458706236929847607 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanP6) = N3.frac (4047688376024490590462377972308502136072745050579362669255645209481705201557121312351191083848267817963347697318233079458706236929847607) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4047688376024490590462377972308502136072745050579362669255645209481705201557121312351191083848267817963347697318233079458706236929847607 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4047688376024490590462377972308502136072745050579362669255645209481705201557121312351191083848267817963347697318233079458706236929847607 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanP6) / (13 : Rat)) = N3.frac (4047688376024490590462377972308502136072745050579362669255645209481705201557121312351191083848267817963347697318233079458706236929847607) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((229633131486386787025004767399966020648627689545324784872555298779367508434846564427411197750131627651512210979680284196685195811 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4047688376024490590462377972308502136072745050579362669255645209481705201557121312351191083848267817963347697318233079458706236929847607 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (225557655125429895215621901839336050317645948185198605112278662979554066101776577242104092717290416433967558252949453872569488515610838850131551475752593 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanH0) - ((q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanP6) / (13 : Rat))) = N3.frac (225557655125429895215621901839336050317645948185198605112278662979554066101776577242104092717290416433967558252949453872569488515610838850131551475752593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((229633131486386787025004767399966020648627689545324784872555298779367508434846564427411197750131627651512210979680284196685195811 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4047688376024490590462377972308502136072745050579362669255645209481705201557121312351191083848267817963347697318233079458706236929847607 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (225557655125457945696067751559127954596994046105001589235479177962852007723078285459150883567985010188178626748927939872111903870851487684353475319669103 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanH0) + ((q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanP6) / (13 : Rat))) = N3.frac (225557655125457945696067751559127954596994046105001589235479177962852007723078285459150883567985010188178626748927939872111903870851487684353475319669103) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((107990017629 : Int) * 274877906944 - (26997504407 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G009082E0AtanUp - q11EdgeS003G009082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((225557655125457945696067751559127954596994046105001589235479177962852007723078285459150883567985010188178626748927939872111903870851487684353475319669103 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (225557655127553334517565070751754789216278216616999014841377433452476310188492166850067236173183619844460321456811750930400176509892515916696575939158383 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanH0) + ((q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G009082E0AtanUp - q11EdgeS003G009082E0AtanDown)) = N3.frac (225557655127553334517565070751754789216278216616999014841377433452476310188492166850067236173183619844460321456811750930400176509892515916696575939158383) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G009082E0AtanSeries.lo = N3.frac (225557655125429895215621901839336050317645948185198605112278662979554066101776577242104092717290416433967558252949453872569488515610838850131551475752593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_27f2b133929361cf
  have hBridge52 : q11EdgeS003G009082E0AtanSeries.hi = N3.frac (225557655127553334517565070751754789216278216616999014841377433452476310188492166850067236173183619844460321456811750930400176509892515916696575939158383) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6469967645112cab
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (225557655125429895215621901839336050317645948185198605112278662979554066101776577242104092717290416433967558252949453872569488515610838850131551475752593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (225557655125429895215621901839336050317645948185198605112278662979554066101776577242104092717290416433967558252949453872569488515610838850131551475752593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanH0) - ((q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanP6) / (13 : Rat))) = q11EdgeS003G009082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (225557655127553334517565070751754789216278216616999014841377433452476310188492166850067236173183619844460321456811750930400176509892515916696575939158383 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (225557655127553334517565070751754789216278216616999014841377433452476310188492166850067236173183619844460321456811750930400176509892515916696575939158383 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanH0) + ((q11EdgeS003G009082E0AtanDown * q11EdgeS003G009082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G009082E0AtanUp - q11EdgeS003G009082E0AtanDown)) = q11EdgeS003G009082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d50edf8cd834d064 : q11EdgeS003G009082E0AtanShifted.lo = N3.frac (225557655125429895215621901839336050317645948185198605112278662979554066101776577242104092717290416433967558252949453872569488515610838850131551475752593) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G009082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e81792905cdeca4e : q11EdgeS003G009082E0AtanShifted.hi = N3.frac (225557655127553334517565070751754789216278216616999014841377433452476310188492166850067236173183619844460321456811750930400176509892515916696575939158383) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G009082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E0AtanShifted_exact : atanS q11EdgeS003G009082E0AtanReduced = q11EdgeS003G009082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G009082E0AtanReduced q11EdgeS003G009082E0AtanRatio q11EdgeS003G009082E0AtanIndex q11EdgeS003G009082E0AtanSeries q11EdgeS003G009082E0AtanShifted
    q11EdgeS003G009082E0AtanIndex_exact q11EdgeS003G009082E0AtanRatio_exact q11EdgeS003G009082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082E0AtanSeries.lo = N3.frac (225557655125429895215621901839336050317645948185198605112278662979554066101776577242104092717290416433967558252949453872569488515610838850131551475752593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_27f2b133929361cf
  have hBridge5 : q11EdgeS003G009082E0AtanSeries.hi = N3.frac (225557655127553334517565070751754789216278216616999014841377433452476310188492166850067236173183619844460321456811750930400176509892515916696575939158383) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6469967645112cab
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (225557655125429895215621901839336050317645948185198605112278662979554066101776577242104092717290416433967558252949453872569488515610838850131551475752593 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (225557655125429895215621901839336050317645948185198605112278662979554066101776577242104092717290416433967558252949453872569488515610838850131551475752593 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G009082E0AtanSeries.lo) = N3.frac (225557655125429895215621901839336050317645948185198605112278662979554066101776577242104092717290416433967558252949453872569488515610838850131551475752593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (225557655127553334517565070751754789216278216616999014841377433452476310188492166850067236173183619844460321456811750930400176509892515916696575939158383 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (225557655127553334517565070751754789216278216616999014841377433452476310188492166850067236173183619844460321456811750930400176509892515916696575939158383 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G009082E0AtanSeries.hi) = N3.frac (225557655127553334517565070751754789216278216616999014841377433452476310188492166850067236173183619844460321456811750930400176509892515916696575939158383) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G009082E0AtanShifted.lo = N3.frac (225557655125429895215621901839336050317645948185198605112278662979554066101776577242104092717290416433967558252949453872569488515610838850131551475752593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d50edf8cd834d064
  have hBridge17 : q11EdgeS003G009082E0AtanShifted.hi = N3.frac (225557655127553334517565070751754789216278216616999014841377433452476310188492166850067236173183619844460321456811750930400176509892515916696575939158383) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e81792905cdeca4e
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (225557655125429895215621901839336050317645948185198605112278662979554066101776577242104092717290416433967558252949453872569488515610838850131551475752593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (225557655125429895215621901839336050317645948185198605112278662979554066101776577242104092717290416433967558252949453872569488515610838850131551475752593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G009082E0AtanSeries.lo) = q11EdgeS003G009082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (225557655127553334517565070751754789216278216616999014841377433452476310188492166850067236173183619844460321456811750930400176509892515916696575939158383 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (225557655127553334517565070751754789216278216616999014841377433452476310188492166850067236173183619844460321456811750930400176509892515916696575939158383 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G009082E0AtanSeries.hi) = q11EdgeS003G009082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G009082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_954bd88bf0338c52 : q11EdgeS003G009082E0AtanPositive.lo = N3.frac (64724099593294130531133866831821703332499421321103372761317988492777254488999699904823826659296489311701449062449508572982752578843891601384418266916278877685919164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G009082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e56bfb35e040c576 : q11EdgeS003G009082E0AtanPositive.hi = N3.frac (64724099593334631921847800600707496971380325587074324748143548381583321266932693088343992613967516925846466135482152599111841125199454124169251138551095285143043135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G009082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E0AtanPositive_exact : atanP q11EdgeS003G009082E0AtanMagnitude = q11EdgeS003G009082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G009082E0AtanMagnitude q11EdgeS003G009082E0AtanReduced q11EdgeS003G009082E0AtanShifted q11EdgeS003G009082E0AtanPositive
    q11EdgeS003G009082E0AtanReduced_exact q11EdgeS003G009082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082E0AtanMagnitude = N3.frac (12024010947766020327121) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (1 : Int) * 1180954454150000000000 < (12024010947766020327121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10843056493616020327120 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G009082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G009082E0AtanShifted.lo = N3.frac (225557655125429895215621901839336050317645948185198605112278662979554066101776577242104092717290416433967558252949453872569488515610838850131551475752593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d50edf8cd834d064
  have hBridge24 : q11EdgeS003G009082E0AtanShifted.hi = N3.frac (225557655127553334517565070751754789216278216616999014841377433452476310188492166850067236173183619844460321456811750930400176509892515916696575939158383) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e81792905cdeca4e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (225557655127553334517565070751754789216278216616999014841377433452476310188492166850067236173183619844460321456811750930400176509892515916696575939158383 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64724099593294130531133866831821703332499421321103372761317988492777254488999699904823826659296489311701449062449508572982752578843891601384418266916278877685919164813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082E0AtanShifted.hi) = N3.frac (64724099593294130531133866831821703332499421321103372761317988492777254488999699904823826659296489311701449062449508572982752578843891601384418266916278877685919164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (225557655125429895215621901839336050317645948185198605112278662979554066101776577242104092717290416433967558252949453872569488515610838850131551475752593 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64724099593334631921847800600707496971380325587074324748143548381583321266932693088343992613967516925846466135482152599111841125199454124169251138551095285143043135091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082E0AtanShifted.lo) = N3.frac (64724099593334631921847800600707496971380325587074324748143548381583321266932693088343992613967516925846466135482152599111841125199454124169251138551095285143043135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G009082E0AtanPositive.lo = N3.frac (64724099593294130531133866831821703332499421321103372761317988492777254488999699904823826659296489311701449062449508572982752578843891601384418266916278877685919164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_954bd88bf0338c52
  have hBridge46 : q11EdgeS003G009082E0AtanPositive.hi = N3.frac (64724099593334631921847800600707496971380325587074324748143548381583321266932693088343992613967516925846466135482152599111841125199454124169251138551095285143043135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e56bfb35e040c576
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (64724099593294130531133866831821703332499421321103372761317988492777254488999699904823826659296489311701449062449508572982752578843891601384418266916278877685919164813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64724099593294130531133866831821703332499421321103372761317988492777254488999699904823826659296489311701449062449508572982752578843891601384418266916278877685919164813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082E0AtanShifted.hi) = q11EdgeS003G009082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (64724099593334631921847800600707496971380325587074324748143548381583321266932693088343992613967516925846466135482152599111841125199454124169251138551095285143043135091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64724099593334631921847800600707496971380325587074324748143548381583321266932693088343992613967516925846466135482152599111841125199454124169251138551095285143043135091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082E0AtanShifted.lo) = q11EdgeS003G009082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G009082E0AtanValue_exact : atanI q11EdgeS003G009082E0AtanArgument = q11EdgeS003G009082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G009082E0AtanArgument q11EdgeS003G009082E0AtanMagnitude q11EdgeS003G009082E0AtanPositive q11EdgeS003G009082E0AtanValue
    q11EdgeS003G009082E0AtanMagnitude_exact q11EdgeS003G009082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082E0AtanArgument = N3.frac (12024010947766020327121) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (0 : Int) * 1180954454150000000000 ≤ (12024010947766020327121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12024010947766020327121 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G009082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082E0AtanPositive.lo = N3.frac (64724099593294130531133866831821703332499421321103372761317988492777254488999699904823826659296489311701449062449508572982752578843891601384418266916278877685919164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_954bd88bf0338c52
  have hBridge10 : q11EdgeS003G009082E0AtanPositive.hi = N3.frac (64724099593334631921847800600707496971380325587074324748143548381583321266932693088343992613967516925846466135482152599111841125199454124169251138551095285143043135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e56bfb35e040c576
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1619464052658 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (64724099593294130531133866831821703332499421321103372761317988492777254488999699904823826659296489311701449062449508572982752578843891601384418266916278877685919164813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12168083100729493399775181467989644285355516269840084072134261441636662171313534789653573098637899278496334933346568528228277332656708827091294432411384978296052645888 rfl
  have hInt13 : (64724099593294130531133866831821703332499421321103372761317988492777254488999699904823826659296489311701449062449508572982752578843891601384418266916278877685919164813 : Int) * 1099511627776 < ((1619464052658 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31775405477077965994782333287020723290408734772767298893631590197839859695916572197321173280266786921783166351767106886873427062491272676540530873188615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS003G009082E0AtanPositive.lo) = N3.frac (1619464052658) 1099511627776 := root129_rdn_cert (1619464052658 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1619464052660 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (64724099593334631921847800600707496971380325587074324748143548381583321266932693088343992613967516925846466135482152599111841125199454124169251138551095285143043135091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12756344553991122997091212440548649190135129394145361410100453991420992172253394344677429334966577567650339602589317019768754836801406618768915524906226466087675887615 rfl
  have hInt17 : (64724099593334631921847800600707496971380325587074324748143548381583321266932693088343992613967516925846466135482152599111841125199454124169251138551095285143043135091 : Int) * 1099511627776 ≤ (1619464052660 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31187144023816336397466302314461718385629121648462021555665397648055529694976712642297317043938108632629161682524358395332949558346574884862909780693773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS003G009082E0AtanPositive.hi) = N3.frac (1619464052660) 1099511627776 := root129_rup_cert (1619464052660 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G009082E0AtanValue.lo = N3.frac (809732026329) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G009082E0AtanValue.hi = N3.frac (404866013165) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1619464052658 : Int) * 549755813888 = (809732026329 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G009082E0AtanPositive.lo) = q11EdgeS003G009082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1619464052660 : Int) * 274877906944 = (404866013165 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G009082E0AtanPositive.hi) = q11EdgeS003G009082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G009082E0 : EV := ⟨⟨((1336616985 : Rat) / 34359738368), ((21385871965 : Rat) / 549755813888)⟩, ⟨((1916857916303 : Rat) / 2199023255552), ((958428958323 : Rat) / 1099511627776)⟩, ⟨((809732026329 : Rat) / 549755813888), ((404866013165 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G009082E0AtU_exact : edge q11EdgeS003G009082E0U q11EdgeS003G009082Y = q11EdgeS003G009082E0 := by
  refine q11Edge082_exact q11EdgeS003G009082E0U q11EdgeS003G009082Y q11EdgeS003G009082E0LogArgument q11EdgeS003G009082E0AtanArgument q11EdgeS003G009082E0LogValue q11EdgeS003G009082E0AtanValue q11EdgeS003G009082E0
    q11EdgeS003G009082E0LogArgument_exact q11EdgeS003G009082E0AtanArgument_exact q11EdgeS003G009082E0LogValue_exact q11EdgeS003G009082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082E0U = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hBridge5 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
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
  have hInt17 : 0 < (5053189428987880645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5053189428987880644999 rfl
  have hInt18 : (0 : Int) * 5053189428987880645000 ≤ (12024010947766020327121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12024010947766020327121 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G009082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1010637885797576129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010637885797576128 rfl
  have hInt22 : (0 : Int) * 1010637885797576129 ≤ (236190890830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236190890830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G009082E0LogValue.lo = N3.frac (1916857916303) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G009082E0LogValue.hi = N3.frac (958428958323) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1916857916303 : Int) * (2199023255552 : Int) = (1916857916303 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E0LogValue.lo) = N3.frac (1916857916303) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (958428958323 : Int) * (1099511627776 : Int) = (958428958323 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E0LogValue.hi) = N3.frac (958428958323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G009082E0AtanValue.lo = N3.frac (809732026329) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G009082E0AtanValue.hi = N3.frac (404866013165) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1916857916303 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-282165339249 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E0LogValue.lo) - (1 : Rat)) = N3.frac (-282165339249) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12024010947766020327121 : Int) * (-282165339249 : Int) * (11112081069053881216320709591040000 : Int) = (-3392759128210089144276726920472129 : Int) * 5053189428987880645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3392759128210089144276726920472129) (11112081069053881216320709591040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (236190890830000000 : Int) * (809732026329 : Int) * (4340656667599172350125277184 : Int) = (1494151004939277536430234375 : Int) * 1010637885797576129 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G009082Y * q11EdgeS003G009082E0AtanValue.lo) = N3.frac (1494151004939277536430234375) (4340656667599172350125277184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3392759128210089144276726920472129 : Int) * 4340656667599172350125277184 + (1494151004939277536430234375 : Int) * 11112081069053881216320709591040000) * (11112081069053881216320709591040000 : Int) = (432267444434461348984673079527871 : Int) * 11112081069053881216320709591040000 * 4340656667599172350125277184 := rfl
  have hBridge57 : ((q11EdgeS003G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082E0AtanValue.lo)) = N3.frac (432267444434461348984673079527871) (11112081069053881216320709591040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((958428958323 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-141082669453 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E0LogValue.hi) - (1 : Rat)) = N3.frac (-141082669453) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5556040534526940608160354795520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12024010947766020327121 : Int) * (-141082669453 : Int) * (5556040534526940608160354795520000 : Int) = (-1696379562042926694596490974134813 : Int) * 5053189428987880645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1696379562042926694596490974134813) (5556040534526940608160354795520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2170328333799586175062638592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (236190890830000000 : Int) * (404866013165 : Int) * (2170328333799586175062638592 : Int) = (747075502470561388882421875 : Int) * 1010637885797576129 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G009082Y * q11EdgeS003G009082E0AtanValue.hi) = N3.frac (747075502470561388882421875) (2170328333799586175062638592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5556040534526940608160354795520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2170328333799586175062638592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5556040534526940608160354795520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1696379562042926694596490974134813 : Int) * 2170328333799586175062638592 + (747075502470561388882421875 : Int) * 5556040534526940608160354795520000) * (5556040534526940608160354795520000 : Int) = (216133724281710460942509025865187 : Int) * 5556040534526940608160354795520000 * 2170328333799586175062638592 := rfl
  have hBridge77 : ((q11EdgeS003G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082E0AtanValue.hi)) = N3.frac (216133724281710460942509025865187) (5556040534526940608160354795520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11112081069053881216320709591040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (42771743520 : Int) * 11112081069053881216320709591040000 ≤ (432267444434461348984673079527871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5686213126879673854529174708944896 rfl
  have hInt80 : (432267444434461348984673079527871 : Int) * 1099511627776 < ((42771743520 : Int)+1) * 11112081069053881216320709591040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5425867942174207361791534882095103 rfl
  have hBridge81 : (rdn ((q11EdgeS003G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082E0AtanValue.lo))) = N3.frac (42771743520) 1099511627776 := root129_rdn_cert (42771743520 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5556040534526940608160354795520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((42771743930 : Int)-1) * 5556040534526940608160354795520000 < (216133724281710460942509025865187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 342058452399147098835248702554111 rfl
  have hInt84 : (216133724281710460942509025865187 : Int) * 1099511627776 ≤ (42771743930 : Int) * 5556040534526940608160354795520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5213982082127793509325106092965888 rfl
  have hBridge85 : (rup ((q11EdgeS003G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082E0AtanValue.hi))) = N3.frac (42771743930) 1099511627776 := root129_rup_cert (42771743930 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G009082E0.g.lo = N3.frac (1336616985) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (42771743520 : Int) * 34359738368 = (1336616985 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082E0AtanValue.lo))) = q11EdgeS003G009082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G009082E0.g.hi = N3.frac (21385871965) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (42771743930 : Int) * 549755813888 = (21385871965 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082E0AtanValue.hi))) = q11EdgeS003G009082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G009082E0.l.lo = N3.frac (1916857916303) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1916857916303 : Int) * 2199023255552 = (1916857916303 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E0LogValue.lo) = q11EdgeS003G009082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G009082E0.l.hi = N3.frac (958428958323) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (958428958323 : Int) * 1099511627776 = (958428958323 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E0LogValue.hi) = q11EdgeS003G009082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G009082E0.a.lo = N3.frac (809732026329) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (809732026329 : Int) * 549755813888 = (809732026329 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G009082E0AtanValue.lo = q11EdgeS003G009082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G009082E0.a.hi = N3.frac (404866013165) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (404866013165 : Int) * 274877906944 = (404866013165 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G009082E0AtanValue.hi = q11EdgeS003G009082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G009082E0_exact : edge (q11EdgeS003G009082X) q11EdgeS003G009082Y = q11EdgeS003G009082E0 := by
  rw [q11EdgeS003G009082E0U_exact]
  exact q11EdgeS003G009082E0AtU_exact

end Li2Lean.P0.Q11Data
end
