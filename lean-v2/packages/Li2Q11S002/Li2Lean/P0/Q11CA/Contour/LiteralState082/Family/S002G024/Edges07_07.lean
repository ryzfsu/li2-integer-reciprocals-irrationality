/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G024.Coordinates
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
def q11EdgeS002G024082P07U : Rat := ((7957329829446302947 : Rat) / 6290323220321280625)
def q11EdgeS002G024082P07LogArgument : Rat := ((64640716762638602031832223446500884809 : Rat) / 39568166216113086351250446240000390625)
def q11EdgeS002G024082P07AtanArgument : Rat := ((7957329829446302947 : Rat) / 1149616783125000000)
theorem q11EdgeS002G024082P07U_exact : q11EdgeS002G024082X - pinnedEdge 7 = q11EdgeS002G024082P07U := by
  have hBridge1 : q11EdgeS002G024082X = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6290323220321280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120271547618461949201 : Int) * 32 - (36 : Int) * 50322585762570245000) * (6290323220321280625 : Int) = (7957329829446302947 : Int) * 50322585762570245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G024082X - pinnedEdge 7) = N3.frac (7957329829446302947) (6290323220321280625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G024082P07U = N3.frac (7957329829446302947) (6290323220321280625) := rfl
  have hInt9 : (6290323220321280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6290323220321280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7957329829446302947 : Int) * 6290323220321280625 = (7957329829446302947 : Int) * 6290323220321280625 := rfl
  have hBridge12 : (q11EdgeS002G024082X - pinnedEdge 7) = q11EdgeS002G024082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G024082P07LogArgument_exact : q11EdgeS002G024082P07U ^ 2 + q11EdgeS002G024082Y ^ 2 = q11EdgeS002G024082P07LogArgument := by
  have hBridge1 : q11EdgeS002G024082P07U = N3.frac (7957329829446302947) (6290323220321280625) := rfl
  have hInt2 : (6290323220321280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6290323220321280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39568166216113086351250446240000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7957329829446302947 : Int) * (7957329829446302947 : Int) * (39568166216113086351250446240000390625 : Int) = (63319098014595928747066598446500884809 : Int) * 6290323220321280625 * 6290323220321280625 := rfl
  have hBridge6 : (q11EdgeS002G024082P07U * q11EdgeS002G024082P07U) = N3.frac (63319098014595928747066598446500884809) (39568166216113086351250446240000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P07U ^ 2) = (q11EdgeS002G024082P07U * q11EdgeS002G024082P07U) := pow_two q11EdgeS002G024082P07U
  have hBridge8 : (q11EdgeS002G024082P07U ^ 2) = N3.frac (63319098014595928747066598446500884809) (39568166216113086351250446240000390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt10 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1839386853000000 : Int) * (1839386853000000 : Int) * (101294505513249501059201142374401 : Int) = (3383343994989243609000000000000 : Int) * 10064517152514049 * 10064517152514049 := rfl
  have hBridge14 : (q11EdgeS002G024082Y * q11EdgeS002G024082Y) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G024082Y ^ 2) = (q11EdgeS002G024082Y * q11EdgeS002G024082Y) := pow_two q11EdgeS002G024082Y
  have hBridge16 : (q11EdgeS002G024082Y ^ 2) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := hBridge15.trans hBridge14
  have hInt17 : (39568166216113086351250446240000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39568166216113086351250446240000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((63319098014595928747066598446500884809 : Int) * 101294505513249501059201142374401 + (3383343994989243609000000000000 : Int) * 39568166216113086351250446240000390625) * (39568166216113086351250446240000390625 : Int) = (64640716762638602031832223446500884809 : Int) * 39568166216113086351250446240000390625 * 101294505513249501059201142374401 := rfl
  have hBridge21 : ((q11EdgeS002G024082P07U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = N3.frac (64640716762638602031832223446500884809) (39568166216113086351250446240000390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G024082P07LogArgument = N3.frac (64640716762638602031832223446500884809) (39568166216113086351250446240000390625) := rfl
  have hInt23 : (39568166216113086351250446240000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39568166216113086351250446240000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64640716762638602031832223446500884809 : Int) * 39568166216113086351250446240000390625 = (64640716762638602031832223446500884809 : Int) * 39568166216113086351250446240000390625 := rfl
  have hBridge26 : ((q11EdgeS002G024082P07U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = q11EdgeS002G024082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G024082P07AtanArgument_exact : q11EdgeS002G024082P07U / q11EdgeS002G024082Y = q11EdgeS002G024082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G024082P07U = N3.frac (7957329829446302947) (6290323220321280625) := rfl
  have hBridge2 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt3 : (6290323220321280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149616783125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1839386853000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7957329829446302947 : Int) * 10064517152514049 * (1149616783125000000 : Int) = (7957329829446302947 : Int) * 6290323220321280625 * (1839386853000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G024082P07U / q11EdgeS002G024082Y) = N3.frac (7957329829446302947) (1149616783125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G024082P07AtanArgument = N3.frac (7957329829446302947) (1149616783125000000) := rfl
  have hInt10 : (1149616783125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1149616783125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7957329829446302947 : Int) * 1149616783125000000 = (7957329829446302947 : Int) * 1149616783125000000 := rfl
  have hBridge13 : (q11EdgeS002G024082P07U / q11EdgeS002G024082Y) = q11EdgeS002G024082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G024082P07LogK : Int := 1
def q11EdgeS002G024082P07LogDown : Rat := ((898111114375 : Rat) / 1099511627776)
def q11EdgeS002G024082P07LogUp : Rat := ((112263889297 : Rat) / 137438953472)
def q11EdgeS002G024082P07LogY : Rat := ((-201400513401 : Rat) / 1997622742151)
theorem q11EdgeS002G024082P07LogK_exact : logRed q11EdgeS002G024082P07LogArgument = q11EdgeS002G024082P07LogK := by
  have hBridge1 : q11EdgeS002G024082P07LogArgument = N3.frac (64640716762638602031832223446500884809) (39568166216113086351250446240000390625) := rfl
  have hInt2 : (39568166216113086351250446240000390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2392422091881372714321675327887728161 : Int) * 64640716762638602031832223446500884809 + (3908391356155568097135691690314699178 : Int) * 39568166216113086351250446240000390625 = 1 := rfl
  have hBridge4 : q11EdgeS002G024082P07LogArgument.num = (64640716762638602031832223446500884809 : Int) ∧ q11EdgeS002G024082P07LogArgument.den = (39568166216113086351250446240000390625 : Nat) := N3.canonical hInt2 (-2392422091881372714321675327887728161) (3908391356155568097135691690314699178) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 64640716762638602031832223446500884809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (64640716762638602031832223446500884809 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 64640716762638602031832223446500884809 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 39568166216113086351250446240000390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39568166216113086351250446240000390625 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39568166216113086351250446240000390625 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (39568166216113086351250446240000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79136332432226172702500892480000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64640716762638602031832223446500884809 : Int) * 1 * (79136332432226172702500892480000781250 : Int) = (64640716762638602031832223446500884809 : Int) * 39568166216113086351250446240000390625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G024082P07LogArgument / pow2z (1 : Int)) = N3.frac (64640716762638602031832223446500884809) (79136332432226172702500892480000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (79136332432226172702500892480000781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79136332432226172702500892480000781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (64640716762638602031832223446500884809 : Int) * 3 ≤ (4 : Int) * 79136332432226172702500892480000781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122623179440988884714506899580500470573 rfl
  have hBridge42 : (q11EdgeS002G024082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (79136332432226172702500892480000781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79136332432226172702500892480000781249 rfl
  have hInt45 : (2 : Int) * 79136332432226172702500892480000781250 ≤ (64640716762638602031832223446500884809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35649485423463460690494885379501091927 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G024082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (125 : Int) - 124 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G024082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G024082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 64640716762638602031832223446500884809 : Int) - (Nat.log2 39568166216113086351250446240000390625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G024082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G024082P07LogDown_exact : rdn (q11EdgeS002G024082P07LogArgument / pow2z q11EdgeS002G024082P07LogK) = q11EdgeS002G024082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G024082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G024082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P07LogArgument = N3.frac (64640716762638602031832223446500884809) (39568166216113086351250446240000390625) := rfl
  have hInt10 : (39568166216113086351250446240000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79136332432226172702500892480000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64640716762638602031832223446500884809 : Int) * 1 * (79136332432226172702500892480000781250 : Int) = (64640716762638602031832223446500884809 : Int) * 39568166216113086351250446240000390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P07LogArgument / pow2z q11EdgeS002G024082P07LogK) = N3.frac (64640716762638602031832223446500884809) (79136332432226172702500892480000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (79136332432226172702500892480000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (898111114375 : Int) * 79136332432226172702500892480000781250 ≤ (64640716762638602031832223446500884809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39036212948627074745981658459755386034 rfl
  have hInt18 : (64640716762638602031832223446500884809 : Int) * 1099511627776 < ((898111114375 : Int)+1) * 79136332432226172702500892480000781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40100119483599097956519234020245395215 rfl
  have hBridge19 : (rdn (q11EdgeS002G024082P07LogArgument / pow2z q11EdgeS002G024082P07LogK)) = N3.frac (898111114375) 1099511627776 := root129_rdn_cert (898111114375 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082P07LogDown = N3.frac (898111114375) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898111114375 : Int) * 1099511627776 = (898111114375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G024082P07LogArgument / pow2z q11EdgeS002G024082P07LogK)) = q11EdgeS002G024082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082P07LogUp_exact : rup (q11EdgeS002G024082P07LogArgument / pow2z q11EdgeS002G024082P07LogK) = q11EdgeS002G024082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G024082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G024082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P07LogArgument = N3.frac (64640716762638602031832223446500884809) (39568166216113086351250446240000390625) := rfl
  have hInt10 : (39568166216113086351250446240000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79136332432226172702500892480000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64640716762638602031832223446500884809 : Int) * 1 * (79136332432226172702500892480000781250 : Int) = (64640716762638602031832223446500884809 : Int) * 39568166216113086351250446240000390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P07LogArgument / pow2z q11EdgeS002G024082P07LogK) = N3.frac (64640716762638602031832223446500884809) (79136332432226172702500892480000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (79136332432226172702500892480000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((898111114376 : Int)-1) * 79136332432226172702500892480000781250 < (64640716762638602031832223446500884809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39036212948627074745981658459755386033 rfl
  have hInt18 : (64640716762638602031832223446500884809 : Int) * 1099511627776 ≤ (898111114376 : Int) * 79136332432226172702500892480000781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40100119483599097956519234020245395216 rfl
  have hBridge19 : (rup (q11EdgeS002G024082P07LogArgument / pow2z q11EdgeS002G024082P07LogK)) = N3.frac (898111114376) 1099511627776 := root129_rup_cert (898111114376 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082P07LogUp = N3.frac (112263889297) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898111114376 : Int) * 137438953472 = (112263889297 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G024082P07LogArgument / pow2z q11EdgeS002G024082P07LogK)) = q11EdgeS002G024082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082P07LogY_exact : logCoordinate q11EdgeS002G024082P07LogDown = q11EdgeS002G024082P07LogY := by
  have hBridge1 : q11EdgeS002G024082P07LogDown = N3.frac (898111114375) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((898111114375 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-201400513401 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G024082P07LogDown - (1 : Rat)) = N3.frac (-201400513401) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((898111114375 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1997622742151 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G024082P07LogDown + (1 : Rat)) = N3.frac (1997622742151) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-201400513401 : Int) * 1099511627776 * (1997622742151 : Int) = (-201400513401 : Int) * 1099511627776 * (1997622742151 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G024082P07LogDown - (1 : Rat)) / (q11EdgeS002G024082P07LogDown + (1 : Rat))) = N3.frac (-201400513401) (1997622742151) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G024082P07LogDown = ((q11EdgeS002G024082P07LogDown - (1 : Rat)) / (q11EdgeS002G024082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G024082P07LogDown = N3.frac (-201400513401) (1997622742151) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G024082P07LogY = N3.frac (-201400513401) (1997622742151) := rfl
  have hInt23 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-201400513401 : Int) * 1997622742151 = (-201400513401 : Int) * 1997622742151 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G024082P07LogDown = q11EdgeS002G024082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G024082P07LogH0 : Rat := ((390907027403783746650665342813449227142613322586690856873774803219565532141325633881888799371025517901970322419636431134017612 : Rat) / 389578934934635301795604815901238100731379436160216566184793261042779888866006888031466412422462822987033459204934094029590385)
def q11EdgeS002G024082P07LogH1 : Rat := ((98226444047448667140620776571680252538288405884490835827455892681877473756037088570973514973708310881 : Rat) / 292880038779721845109587442820262645856869463428249970177618899896339638659228720113935623345416617155)
def q11EdgeS002G024082P07LogH2 : Rat := ((4928767383919842177690617425976243263385463608818511957579276219469403675232 : Rat) / 24464794458151073918284726601740706158521390484827154577397110151936610554385)
def q11EdgeS002G024082P07LogH3 : Rat := ((176561042548784483108913977228827712202618774650071 : Rat) / 1226152872090550327216600733690970570847126024927277)
def q11EdgeS002G024082P07LogH4 : Rat := ((44260522320731364378456020 : Rat) / 395059165375929182578573299)
def q11EdgeS002G024082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082P07LogP1 : Rat := ((40562166798186380586801 : Rat) / 3990496619958880632106801)
def q11EdgeS002G024082P07LogP2 : Rat := ((1645289375363893573703497296189532285095413601 : Rat) / 15924063273903251002812996541441176244767870453601)
def q11EdgeS002G024082P07LogP3 : Rat := ((66736502074794133082519337161156789138495977757169637211228176480401 : Rat) / 63544920670522269917622666498027808203951663596953648252979506888147040401)
def q11EdgeS002G024082P07LogP4 : Rat := ((2706977128685311086022705536506433528681314540502010668535944373703734932644320325255787201 : Rat) / 253575791151274324770205578199361598144475725911904736084518528048778907930068155942801405493867201)
def q11EdgeS002G024082P07LogP5 : Rat := ((109800857812609226709472762756894177437574897986332607859313284574142632993429812790838463094596537196943565334001 : Rat) / 1011893337492559225443129391951267794107479054961601470609852626085142568483134774107704967331072267498788205727101542934001)
def q11EdgeS002G024082P07LogP6 : Rat := ((4453760709179001629693798162554042325525877840038532988328871551364393311754221509856690258002556042524008157845668108109430187937120801 : Rat) / 4037956943022968449867592321088941154398042329242398587120860796900491535854909336793856278978289989252012848863912086930701556819209185055526240801)
theorem q11EdgeS002G024082P07LogH6_exact : hsum (q11EdgeS002G024082P07LogY ^ 2) 6 0 = q11EdgeS002G024082P07LogH6 := by
  have hBridge1 : q11EdgeS002G024082P07LogY = N3.frac (-201400513401) (1997622742151) := rfl
  have hInt2 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201400513401 : Int) * (-201400513401 : Int) * (3990496619958880632106801 : Int) = (40562166798186380586801 : Int) * 1997622742151 * 1997622742151 := rfl
  have hBridge6 : (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) = N3.frac (40562166798186380586801) (3990496619958880632106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P07LogY ^ 2) = (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) := pow_two q11EdgeS002G024082P07LogY
  have hBridge8 : (q11EdgeS002G024082P07LogY ^ 2) = N3.frac (40562166798186380586801) (3990496619958880632106801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G024082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G024082P07LogH5_exact : hsum (q11EdgeS002G024082P07LogY ^ 2) 5 1 = q11EdgeS002G024082P07LogH5 := by
  have hBridge1 : q11EdgeS002G024082P07LogY = N3.frac (-201400513401) (1997622742151) := rfl
  have hInt2 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201400513401 : Int) * (-201400513401 : Int) * (3990496619958880632106801 : Int) = (40562166798186380586801 : Int) * 1997622742151 * 1997622742151 := rfl
  have hBridge6 : (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) = N3.frac (40562166798186380586801) (3990496619958880632106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P07LogY ^ 2) = (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) := pow_two q11EdgeS002G024082P07LogY
  have hBridge8 : (q11EdgeS002G024082P07LogY ^ 2) = N3.frac (40562166798186380586801) (3990496619958880632106801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40562166798186380586801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3990496619958880632106801 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G024082P07LogY ^ 2) * q11EdgeS002G024082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082P07LogY ^ 2) * q11EdgeS002G024082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082P07LogY ^ 2) * q11EdgeS002G024082P07LogH6)) = q11EdgeS002G024082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P07LogY ^ 2) 5 0 q11EdgeS002G024082P07LogH6 q11EdgeS002G024082P07LogH5 q11EdgeS002G024082P07LogH6_exact hBridge32
theorem q11EdgeS002G024082P07LogH4_exact : hsum (q11EdgeS002G024082P07LogY ^ 2) 4 2 = q11EdgeS002G024082P07LogH4 := by
  have hBridge1 : q11EdgeS002G024082P07LogY = N3.frac (-201400513401) (1997622742151) := rfl
  have hInt2 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201400513401 : Int) * (-201400513401 : Int) * (3990496619958880632106801 : Int) = (40562166798186380586801 : Int) * 1997622742151 * 1997622742151 := rfl
  have hBridge6 : (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) = N3.frac (40562166798186380586801) (3990496619958880632106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P07LogY ^ 2) = (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) := pow_two q11EdgeS002G024082P07LogY
  have hBridge8 : (q11EdgeS002G024082P07LogY ^ 2) = N3.frac (40562166798186380586801) (3990496619958880632106801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P07LogH4 = N3.frac (44260522320731364378456020) (395059165375929182578573299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43895462819547686953174811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40562166798186380586801 : Int) * (1 : Int) * (43895462819547686953174811 : Int) = (40562166798186380586801 : Int) * 3990496619958880632106801 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G024082P07LogY ^ 2) * q11EdgeS002G024082P07LogH5) = N3.frac (40562166798186380586801) (43895462819547686953174811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43895462819547686953174811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (395059165375929182578573299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43895462819547686953174811 + (40562166798186380586801 : Int) * 9) * (395059165375929182578573299 : Int) = (44260522320731364378456020 : Int) * 9 * 43895462819547686953174811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082P07LogY ^ 2) * q11EdgeS002G024082P07LogH5)) = N3.frac (44260522320731364378456020) (395059165375929182578573299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (395059165375929182578573299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (395059165375929182578573299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44260522320731364378456020 : Int) * 395059165375929182578573299 = (44260522320731364378456020 : Int) * 395059165375929182578573299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082P07LogY ^ 2) * q11EdgeS002G024082P07LogH5)) = q11EdgeS002G024082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P07LogY ^ 2) 4 1 q11EdgeS002G024082P07LogH5 q11EdgeS002G024082P07LogH4 q11EdgeS002G024082P07LogH5_exact hBridge32
theorem q11EdgeS002G024082P07LogH3_exact : hsum (q11EdgeS002G024082P07LogY ^ 2) 3 3 = q11EdgeS002G024082P07LogH3 := by
  have hBridge1 : q11EdgeS002G024082P07LogY = N3.frac (-201400513401) (1997622742151) := rfl
  have hInt2 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201400513401 : Int) * (-201400513401 : Int) * (3990496619958880632106801 : Int) = (40562166798186380586801 : Int) * 1997622742151 * 1997622742151 := rfl
  have hBridge6 : (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) = N3.frac (40562166798186380586801) (3990496619958880632106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P07LogY ^ 2) = (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) := pow_two q11EdgeS002G024082P07LogY
  have hBridge8 : (q11EdgeS002G024082P07LogY ^ 2) = N3.frac (40562166798186380586801) (3990496619958880632106801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P07LogH3 = N3.frac (176561042548784483108913977228827712202618774650071) (1226152872090550327216600733690970570847126024927277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P07LogH4 = N3.frac (44260522320731364378456020) (395059165375929182578573299) := rfl
  have hInt19 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (395059165375929182578573299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175164696012935761030942961955852938692446574989611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40562166798186380586801 : Int) * (44260522320731364378456020 : Int) * (175164696012935761030942961955852938692446574989611 : Int) = (199478076549817439710145038996396215738885665780 : Int) * 3990496619958880632106801 * 395059165375929182578573299 := rfl
  have hBridge23 : ((q11EdgeS002G024082P07LogY ^ 2) * q11EdgeS002G024082P07LogH4) = N3.frac (199478076549817439710145038996396215738885665780) (175164696012935761030942961955852938692446574989611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175164696012935761030942961955852938692446574989611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1226152872090550327216600733690970570847126024927277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175164696012935761030942961955852938692446574989611 + (199478076549817439710145038996396215738885665780 : Int) * 7) * (1226152872090550327216600733690970570847126024927277 : Int) = (176561042548784483108913977228827712202618774650071 : Int) * 7 * 175164696012935761030942961955852938692446574989611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082P07LogY ^ 2) * q11EdgeS002G024082P07LogH4)) = N3.frac (176561042548784483108913977228827712202618774650071) (1226152872090550327216600733690970570847126024927277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1226152872090550327216600733690970570847126024927277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1226152872090550327216600733690970570847126024927277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176561042548784483108913977228827712202618774650071 : Int) * 1226152872090550327216600733690970570847126024927277 = (176561042548784483108913977228827712202618774650071 : Int) * 1226152872090550327216600733690970570847126024927277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082P07LogY ^ 2) * q11EdgeS002G024082P07LogH4)) = q11EdgeS002G024082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P07LogY ^ 2) 3 2 q11EdgeS002G024082P07LogH4 q11EdgeS002G024082P07LogH3 q11EdgeS002G024082P07LogH4_exact hBridge32
theorem q11EdgeS002G024082P07LogH2_exact : hsum (q11EdgeS002G024082P07LogY ^ 2) 2 4 = q11EdgeS002G024082P07LogH2 := by
  have hBridge1 : q11EdgeS002G024082P07LogY = N3.frac (-201400513401) (1997622742151) := rfl
  have hInt2 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201400513401 : Int) * (-201400513401 : Int) * (3990496619958880632106801 : Int) = (40562166798186380586801 : Int) * 1997622742151 * 1997622742151 := rfl
  have hBridge6 : (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) = N3.frac (40562166798186380586801) (3990496619958880632106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P07LogY ^ 2) = (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) := pow_two q11EdgeS002G024082P07LogY
  have hBridge8 : (q11EdgeS002G024082P07LogY ^ 2) = N3.frac (40562166798186380586801) (3990496619958880632106801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P07LogH2 = N3.frac (4928767383919842177690617425976243263385463608818511957579276219469403675232) (24464794458151073918284726601740706158521390484827154577397110151936610554385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P07LogH3 = N3.frac (176561042548784483108913977228827712202618774650071) (1226152872090550327216600733690970570847126024927277) := rfl
  have hInt19 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1226152872090550327216600733690970570847126024927277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4892958891630214783656945320348141231704278096965430915479422030387322110877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40562166798186380586801 : Int) * (176561042548784483108913977228827712202618774650071 : Int) * (4892958891630214783656945320348141231704278096965430915479422030387322110877 : Int) = (7161698457925478806734421125620406336237102370616208419970837816416312871 : Int) * 3990496619958880632106801 * 1226152872090550327216600733690970570847126024927277 := rfl
  have hBridge23 : ((q11EdgeS002G024082P07LogY ^ 2) * q11EdgeS002G024082P07LogH3) = N3.frac (7161698457925478806734421125620406336237102370616208419970837816416312871) (4892958891630214783656945320348141231704278096965430915479422030387322110877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4892958891630214783656945320348141231704278096965430915479422030387322110877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24464794458151073918284726601740706158521390484827154577397110151936610554385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4892958891630214783656945320348141231704278096965430915479422030387322110877 + (7161698457925478806734421125620406336237102370616208419970837816416312871 : Int) * 5) * (24464794458151073918284726601740706158521390484827154577397110151936610554385 : Int) = (4928767383919842177690617425976243263385463608818511957579276219469403675232 : Int) * 5 * 4892958891630214783656945320348141231704278096965430915479422030387322110877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082P07LogY ^ 2) * q11EdgeS002G024082P07LogH3)) = N3.frac (4928767383919842177690617425976243263385463608818511957579276219469403675232) (24464794458151073918284726601740706158521390484827154577397110151936610554385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24464794458151073918284726601740706158521390484827154577397110151936610554385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24464794458151073918284726601740706158521390484827154577397110151936610554385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4928767383919842177690617425976243263385463608818511957579276219469403675232 : Int) * 24464794458151073918284726601740706158521390484827154577397110151936610554385 = (4928767383919842177690617425976243263385463608818511957579276219469403675232 : Int) * 24464794458151073918284726601740706158521390484827154577397110151936610554385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082P07LogY ^ 2) * q11EdgeS002G024082P07LogH3)) = q11EdgeS002G024082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P07LogY ^ 2) 2 3 q11EdgeS002G024082P07LogH3 q11EdgeS002G024082P07LogH2 q11EdgeS002G024082P07LogH3_exact hBridge32
theorem q11EdgeS002G024082P07LogH1_exact : hsum (q11EdgeS002G024082P07LogY ^ 2) 1 5 = q11EdgeS002G024082P07LogH1 := by
  have hBridge1 : q11EdgeS002G024082P07LogY = N3.frac (-201400513401) (1997622742151) := rfl
  have hInt2 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201400513401 : Int) * (-201400513401 : Int) * (3990496619958880632106801 : Int) = (40562166798186380586801 : Int) * 1997622742151 * 1997622742151 := rfl
  have hBridge6 : (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) = N3.frac (40562166798186380586801) (3990496619958880632106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P07LogY ^ 2) = (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) := pow_two q11EdgeS002G024082P07LogY
  have hBridge8 : (q11EdgeS002G024082P07LogY ^ 2) = N3.frac (40562166798186380586801) (3990496619958880632106801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P07LogH1 = N3.frac (98226444047448667140620776571680252538288405884490835827455892681877473756037088570973514973708310881) (292880038779721845109587442820262645856869463428249970177618899896339638659228720113935623345416617155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P07LogH2 = N3.frac (4928767383919842177690617425976243263385463608818511957579276219469403675232) (24464794458151073918284726601740706158521390484827154577397110151936610554385) := rfl
  have hInt19 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24464794458151073918284726601740706158521390484827154577397110151936610554385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97626679593240615036529147606754215285623154476083323392539633298779879553076240037978541115138872385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40562166798186380586801 : Int) * (4928767383919842177690617425976243263385463608818511957579276219469403675232 : Int) * (97626679593240615036529147606754215285623154476083323392539633298779879553076240037978541115138872385 : Int) = (199921484736017368030542988308679084221750469469170811638753127699198067653616177664991286189812832 : Int) * 3990496619958880632106801 * 24464794458151073918284726601740706158521390484827154577397110151936610554385 := rfl
  have hBridge23 : ((q11EdgeS002G024082P07LogY ^ 2) * q11EdgeS002G024082P07LogH2) = N3.frac (199921484736017368030542988308679084221750469469170811638753127699198067653616177664991286189812832) (97626679593240615036529147606754215285623154476083323392539633298779879553076240037978541115138872385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97626679593240615036529147606754215285623154476083323392539633298779879553076240037978541115138872385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (292880038779721845109587442820262645856869463428249970177618899896339638659228720113935623345416617155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97626679593240615036529147606754215285623154476083323392539633298779879553076240037978541115138872385 + (199921484736017368030542988308679084221750469469170811638753127699198067653616177664991286189812832 : Int) * 3) * (292880038779721845109587442820262645856869463428249970177618899896339638659228720113935623345416617155 : Int) = (98226444047448667140620776571680252538288405884490835827455892681877473756037088570973514973708310881 : Int) * 3 * 97626679593240615036529147606754215285623154476083323392539633298779879553076240037978541115138872385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082P07LogY ^ 2) * q11EdgeS002G024082P07LogH2)) = N3.frac (98226444047448667140620776571680252538288405884490835827455892681877473756037088570973514973708310881) (292880038779721845109587442820262645856869463428249970177618899896339638659228720113935623345416617155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (292880038779721845109587442820262645856869463428249970177618899896339638659228720113935623345416617155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (292880038779721845109587442820262645856869463428249970177618899896339638659228720113935623345416617155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98226444047448667140620776571680252538288405884490835827455892681877473756037088570973514973708310881 : Int) * 292880038779721845109587442820262645856869463428249970177618899896339638659228720113935623345416617155 = (98226444047448667140620776571680252538288405884490835827455892681877473756037088570973514973708310881 : Int) * 292880038779721845109587442820262645856869463428249970177618899896339638659228720113935623345416617155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082P07LogY ^ 2) * q11EdgeS002G024082P07LogH2)) = q11EdgeS002G024082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P07LogY ^ 2) 1 4 q11EdgeS002G024082P07LogH2 q11EdgeS002G024082P07LogH1 q11EdgeS002G024082P07LogH2_exact hBridge32
theorem q11EdgeS002G024082P07LogH0_exact : hsum (q11EdgeS002G024082P07LogY ^ 2) 0 6 = q11EdgeS002G024082P07LogH0 := by
  have hBridge1 : q11EdgeS002G024082P07LogY = N3.frac (-201400513401) (1997622742151) := rfl
  have hInt2 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201400513401 : Int) * (-201400513401 : Int) * (3990496619958880632106801 : Int) = (40562166798186380586801 : Int) * 1997622742151 * 1997622742151 := rfl
  have hBridge6 : (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) = N3.frac (40562166798186380586801) (3990496619958880632106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P07LogY ^ 2) = (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) := pow_two q11EdgeS002G024082P07LogY
  have hBridge8 : (q11EdgeS002G024082P07LogY ^ 2) = N3.frac (40562166798186380586801) (3990496619958880632106801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P07LogH0 = N3.frac (390907027403783746650665342813449227142613322586690856873774803219565532141325633881888799371025517901970322419636431134017612) (389578934934635301795604815901238100731379436160216566184793261042779888866006888031466412422462822987033459204934094029590385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P07LogH1 = N3.frac (98226444047448667140620776571680252538288405884490835827455892681877473756037088570973514973708310881) (292880038779721845109587442820262645856869463428249970177618899896339638659228720113935623345416617155) := rfl
  have hInt19 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (292880038779721845109587442820262645856869463428249970177618899896339638659228720113935623345416617155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (389578934934635301795604815901238100731379436160216566184793261042779888866006888031466412422462822987033459204934094029590385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40562166798186380586801 : Int) * (98226444047448667140620776571680252538288405884490835827455892681877473756037088570973514973708310881 : Int) * (389578934934635301795604815901238100731379436160216566184793261042779888866006888031466412422462822987033459204934094029590385 : Int) = (1328092469148444855060526912211126411233886426474290688981542176785643275318745850422386948562694914936863214702337104427227 : Int) * 3990496619958880632106801 * 292880038779721845109587442820262645856869463428249970177618899896339638659228720113935623345416617155 := rfl
  have hBridge23 : ((q11EdgeS002G024082P07LogY ^ 2) * q11EdgeS002G024082P07LogH1) = N3.frac (1328092469148444855060526912211126411233886426474290688981542176785643275318745850422386948562694914936863214702337104427227) (389578934934635301795604815901238100731379436160216566184793261042779888866006888031466412422462822987033459204934094029590385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (389578934934635301795604815901238100731379436160216566184793261042779888866006888031466412422462822987033459204934094029590385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (389578934934635301795604815901238100731379436160216566184793261042779888866006888031466412422462822987033459204934094029590385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 389578934934635301795604815901238100731379436160216566184793261042779888866006888031466412422462822987033459204934094029590385 + (1328092469148444855060526912211126411233886426474290688981542176785643275318745850422386948562694914936863214702337104427227 : Int) * 1) * (389578934934635301795604815901238100731379436160216566184793261042779888866006888031466412422462822987033459204934094029590385 : Int) = (390907027403783746650665342813449227142613322586690856873774803219565532141325633881888799371025517901970322419636431134017612 : Int) * 1 * 389578934934635301795604815901238100731379436160216566184793261042779888866006888031466412422462822987033459204934094029590385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082P07LogY ^ 2) * q11EdgeS002G024082P07LogH1)) = N3.frac (390907027403783746650665342813449227142613322586690856873774803219565532141325633881888799371025517901970322419636431134017612) (389578934934635301795604815901238100731379436160216566184793261042779888866006888031466412422462822987033459204934094029590385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (389578934934635301795604815901238100731379436160216566184793261042779888866006888031466412422462822987033459204934094029590385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (389578934934635301795604815901238100731379436160216566184793261042779888866006888031466412422462822987033459204934094029590385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (390907027403783746650665342813449227142613322586690856873774803219565532141325633881888799371025517901970322419636431134017612 : Int) * 389578934934635301795604815901238100731379436160216566184793261042779888866006888031466412422462822987033459204934094029590385 = (390907027403783746650665342813449227142613322586690856873774803219565532141325633881888799371025517901970322419636431134017612 : Int) * 389578934934635301795604815901238100731379436160216566184793261042779888866006888031466412422462822987033459204934094029590385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082P07LogY ^ 2) * q11EdgeS002G024082P07LogH1)) = q11EdgeS002G024082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P07LogY ^ 2) 0 5 q11EdgeS002G024082P07LogH1 q11EdgeS002G024082P07LogH0 q11EdgeS002G024082P07LogH1_exact hBridge32
theorem q11EdgeS002G024082P07LogP0_exact : (q11EdgeS002G024082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G024082P07LogP0 := by
  have hBridge1 : q11EdgeS002G024082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G024082P07LogP1_exact : (q11EdgeS002G024082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G024082P07LogP1 := by
  have hBridge1 : q11EdgeS002G024082P07LogP1 = N3.frac (40562166798186380586801) (3990496619958880632106801) := rfl
  have hBridge2 : q11EdgeS002G024082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082P07LogY = N3.frac (-201400513401) (1997622742151) := rfl
  have hInt4 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201400513401 : Int) * (-201400513401 : Int) * (3990496619958880632106801 : Int) = (40562166798186380586801 : Int) * 1997622742151 * 1997622742151 := rfl
  have hBridge8 : (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) = N3.frac (40562166798186380586801) (3990496619958880632106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P07LogY ^ 2) = (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) := pow_two q11EdgeS002G024082P07LogY
  have hBridge10 : (q11EdgeS002G024082P07LogY ^ 2) = N3.frac (40562166798186380586801) (3990496619958880632106801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40562166798186380586801 : Int) * (3990496619958880632106801 : Int) = (40562166798186380586801 : Int) * 1 * 3990496619958880632106801 := rfl
  have hBridge15 : (q11EdgeS002G024082P07LogP0 * (q11EdgeS002G024082P07LogY ^ 2)) = N3.frac (40562166798186380586801) (3990496619958880632106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40562166798186380586801 : Int) * 3990496619958880632106801 = (40562166798186380586801 : Int) * 3990496619958880632106801 := rfl
  have hBridge19 : (q11EdgeS002G024082P07LogP0 * (q11EdgeS002G024082P07LogY ^ 2)) = q11EdgeS002G024082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P07LogY ^ 2) 0 q11EdgeS002G024082P07LogP0 q11EdgeS002G024082P07LogP1 q11EdgeS002G024082P07LogP0_exact hBridge19
theorem q11EdgeS002G024082P07LogP2_exact : (q11EdgeS002G024082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G024082P07LogP2 := by
  have hBridge1 : q11EdgeS002G024082P07LogP2 = N3.frac (1645289375363893573703497296189532285095413601) (15924063273903251002812996541441176244767870453601) := rfl
  have hBridge2 : q11EdgeS002G024082P07LogP1 = N3.frac (40562166798186380586801) (3990496619958880632106801) := rfl
  have hBridge3 : q11EdgeS002G024082P07LogY = N3.frac (-201400513401) (1997622742151) := rfl
  have hInt4 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201400513401 : Int) * (-201400513401 : Int) * (3990496619958880632106801 : Int) = (40562166798186380586801 : Int) * 1997622742151 * 1997622742151 := rfl
  have hBridge8 : (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) = N3.frac (40562166798186380586801) (3990496619958880632106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P07LogY ^ 2) = (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) := pow_two q11EdgeS002G024082P07LogY
  have hBridge10 : (q11EdgeS002G024082P07LogY ^ 2) = N3.frac (40562166798186380586801) (3990496619958880632106801) := hBridge9.trans hBridge8
  have hInt11 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15924063273903251002812996541441176244767870453601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40562166798186380586801 : Int) * (40562166798186380586801 : Int) * (15924063273903251002812996541441176244767870453601 : Int) = (1645289375363893573703497296189532285095413601 : Int) * 3990496619958880632106801 * 3990496619958880632106801 := rfl
  have hBridge15 : (q11EdgeS002G024082P07LogP1 * (q11EdgeS002G024082P07LogY ^ 2)) = N3.frac (1645289375363893573703497296189532285095413601) (15924063273903251002812996541441176244767870453601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15924063273903251002812996541441176244767870453601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15924063273903251002812996541441176244767870453601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1645289375363893573703497296189532285095413601 : Int) * 15924063273903251002812996541441176244767870453601 = (1645289375363893573703497296189532285095413601 : Int) * 15924063273903251002812996541441176244767870453601 := rfl
  have hBridge19 : (q11EdgeS002G024082P07LogP1 * (q11EdgeS002G024082P07LogY ^ 2)) = q11EdgeS002G024082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P07LogY ^ 2) 1 q11EdgeS002G024082P07LogP1 q11EdgeS002G024082P07LogP2 q11EdgeS002G024082P07LogP1_exact hBridge19
theorem q11EdgeS002G024082P07LogP3_exact : (q11EdgeS002G024082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G024082P07LogP3 := by
  have hBridge1 : q11EdgeS002G024082P07LogP3 = N3.frac (66736502074794133082519337161156789138495977757169637211228176480401) (63544920670522269917622666498027808203951663596953648252979506888147040401) := rfl
  have hBridge2 : q11EdgeS002G024082P07LogP2 = N3.frac (1645289375363893573703497296189532285095413601) (15924063273903251002812996541441176244767870453601) := rfl
  have hBridge3 : q11EdgeS002G024082P07LogY = N3.frac (-201400513401) (1997622742151) := rfl
  have hInt4 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201400513401 : Int) * (-201400513401 : Int) * (3990496619958880632106801 : Int) = (40562166798186380586801 : Int) * 1997622742151 * 1997622742151 := rfl
  have hBridge8 : (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) = N3.frac (40562166798186380586801) (3990496619958880632106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P07LogY ^ 2) = (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) := pow_two q11EdgeS002G024082P07LogY
  have hBridge10 : (q11EdgeS002G024082P07LogY ^ 2) = N3.frac (40562166798186380586801) (3990496619958880632106801) := hBridge9.trans hBridge8
  have hInt11 : (15924063273903251002812996541441176244767870453601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63544920670522269917622666498027808203951663596953648252979506888147040401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1645289375363893573703497296189532285095413601 : Int) * (40562166798186380586801 : Int) * (63544920670522269917622666498027808203951663596953648252979506888147040401 : Int) = (66736502074794133082519337161156789138495977757169637211228176480401 : Int) * 15924063273903251002812996541441176244767870453601 * 3990496619958880632106801 := rfl
  have hBridge15 : (q11EdgeS002G024082P07LogP2 * (q11EdgeS002G024082P07LogY ^ 2)) = N3.frac (66736502074794133082519337161156789138495977757169637211228176480401) (63544920670522269917622666498027808203951663596953648252979506888147040401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63544920670522269917622666498027808203951663596953648252979506888147040401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63544920670522269917622666498027808203951663596953648252979506888147040401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66736502074794133082519337161156789138495977757169637211228176480401 : Int) * 63544920670522269917622666498027808203951663596953648252979506888147040401 = (66736502074794133082519337161156789138495977757169637211228176480401 : Int) * 63544920670522269917622666498027808203951663596953648252979506888147040401 := rfl
  have hBridge19 : (q11EdgeS002G024082P07LogP2 * (q11EdgeS002G024082P07LogY ^ 2)) = q11EdgeS002G024082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P07LogY ^ 2) 2 q11EdgeS002G024082P07LogP2 q11EdgeS002G024082P07LogP3 q11EdgeS002G024082P07LogP2_exact hBridge19
theorem q11EdgeS002G024082P07LogP4_exact : (q11EdgeS002G024082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G024082P07LogP4 := by
  have hBridge1 : q11EdgeS002G024082P07LogP4 = N3.frac (2706977128685311086022705536506433528681314540502010668535944373703734932644320325255787201) (253575791151274324770205578199361598144475725911904736084518528048778907930068155942801405493867201) := rfl
  have hBridge2 : q11EdgeS002G024082P07LogP3 = N3.frac (66736502074794133082519337161156789138495977757169637211228176480401) (63544920670522269917622666498027808203951663596953648252979506888147040401) := rfl
  have hBridge3 : q11EdgeS002G024082P07LogY = N3.frac (-201400513401) (1997622742151) := rfl
  have hInt4 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201400513401 : Int) * (-201400513401 : Int) * (3990496619958880632106801 : Int) = (40562166798186380586801 : Int) * 1997622742151 * 1997622742151 := rfl
  have hBridge8 : (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) = N3.frac (40562166798186380586801) (3990496619958880632106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P07LogY ^ 2) = (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) := pow_two q11EdgeS002G024082P07LogY
  have hBridge10 : (q11EdgeS002G024082P07LogY ^ 2) = N3.frac (40562166798186380586801) (3990496619958880632106801) := hBridge9.trans hBridge8
  have hInt11 : (63544920670522269917622666498027808203951663596953648252979506888147040401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (253575791151274324770205578199361598144475725911904736084518528048778907930068155942801405493867201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66736502074794133082519337161156789138495977757169637211228176480401 : Int) * (40562166798186380586801 : Int) * (253575791151274324770205578199361598144475725911904736084518528048778907930068155942801405493867201 : Int) = (2706977128685311086022705536506433528681314540502010668535944373703734932644320325255787201 : Int) * 63544920670522269917622666498027808203951663596953648252979506888147040401 * 3990496619958880632106801 := rfl
  have hBridge15 : (q11EdgeS002G024082P07LogP3 * (q11EdgeS002G024082P07LogY ^ 2)) = N3.frac (2706977128685311086022705536506433528681314540502010668535944373703734932644320325255787201) (253575791151274324770205578199361598144475725911904736084518528048778907930068155942801405493867201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (253575791151274324770205578199361598144475725911904736084518528048778907930068155942801405493867201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (253575791151274324770205578199361598144475725911904736084518528048778907930068155942801405493867201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2706977128685311086022705536506433528681314540502010668535944373703734932644320325255787201 : Int) * 253575791151274324770205578199361598144475725911904736084518528048778907930068155942801405493867201 = (2706977128685311086022705536506433528681314540502010668535944373703734932644320325255787201 : Int) * 253575791151274324770205578199361598144475725911904736084518528048778907930068155942801405493867201 := rfl
  have hBridge19 : (q11EdgeS002G024082P07LogP3 * (q11EdgeS002G024082P07LogY ^ 2)) = q11EdgeS002G024082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P07LogY ^ 2) 3 q11EdgeS002G024082P07LogP3 q11EdgeS002G024082P07LogP4 q11EdgeS002G024082P07LogP3_exact hBridge19
theorem q11EdgeS002G024082P07LogP5_exact : (q11EdgeS002G024082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G024082P07LogP5 := by
  have hBridge1 : q11EdgeS002G024082P07LogP5 = N3.frac (109800857812609226709472762756894177437574897986332607859313284574142632993429812790838463094596537196943565334001) (1011893337492559225443129391951267794107479054961601470609852626085142568483134774107704967331072267498788205727101542934001) := rfl
  have hBridge2 : q11EdgeS002G024082P07LogP4 = N3.frac (2706977128685311086022705536506433528681314540502010668535944373703734932644320325255787201) (253575791151274324770205578199361598144475725911904736084518528048778907930068155942801405493867201) := rfl
  have hBridge3 : q11EdgeS002G024082P07LogY = N3.frac (-201400513401) (1997622742151) := rfl
  have hInt4 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201400513401 : Int) * (-201400513401 : Int) * (3990496619958880632106801 : Int) = (40562166798186380586801 : Int) * 1997622742151 * 1997622742151 := rfl
  have hBridge8 : (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) = N3.frac (40562166798186380586801) (3990496619958880632106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P07LogY ^ 2) = (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) := pow_two q11EdgeS002G024082P07LogY
  have hBridge10 : (q11EdgeS002G024082P07LogY ^ 2) = N3.frac (40562166798186380586801) (3990496619958880632106801) := hBridge9.trans hBridge8
  have hInt11 : (253575791151274324770205578199361598144475725911904736084518528048778907930068155942801405493867201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1011893337492559225443129391951267794107479054961601470609852626085142568483134774107704967331072267498788205727101542934001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2706977128685311086022705536506433528681314540502010668535944373703734932644320325255787201 : Int) * (40562166798186380586801 : Int) * (1011893337492559225443129391951267794107479054961601470609852626085142568483134774107704967331072267498788205727101542934001 : Int) = (109800857812609226709472762756894177437574897986332607859313284574142632993429812790838463094596537196943565334001 : Int) * 253575791151274324770205578199361598144475725911904736084518528048778907930068155942801405493867201 * 3990496619958880632106801 := rfl
  have hBridge15 : (q11EdgeS002G024082P07LogP4 * (q11EdgeS002G024082P07LogY ^ 2)) = N3.frac (109800857812609226709472762756894177437574897986332607859313284574142632993429812790838463094596537196943565334001) (1011893337492559225443129391951267794107479054961601470609852626085142568483134774107704967331072267498788205727101542934001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1011893337492559225443129391951267794107479054961601470609852626085142568483134774107704967331072267498788205727101542934001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1011893337492559225443129391951267794107479054961601470609852626085142568483134774107704967331072267498788205727101542934001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109800857812609226709472762756894177437574897986332607859313284574142632993429812790838463094596537196943565334001 : Int) * 1011893337492559225443129391951267794107479054961601470609852626085142568483134774107704967331072267498788205727101542934001 = (109800857812609226709472762756894177437574897986332607859313284574142632993429812790838463094596537196943565334001 : Int) * 1011893337492559225443129391951267794107479054961601470609852626085142568483134774107704967331072267498788205727101542934001 := rfl
  have hBridge19 : (q11EdgeS002G024082P07LogP4 * (q11EdgeS002G024082P07LogY ^ 2)) = q11EdgeS002G024082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P07LogY ^ 2) 4 q11EdgeS002G024082P07LogP4 q11EdgeS002G024082P07LogP5 q11EdgeS002G024082P07LogP4_exact hBridge19
theorem q11EdgeS002G024082P07LogP6_exact : (q11EdgeS002G024082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G024082P07LogP6 := by
  have hBridge1 : q11EdgeS002G024082P07LogP6 = N3.frac (4453760709179001629693798162554042325525877840038532988328871551364393311754221509856690258002556042524008157845668108109430187937120801) (4037956943022968449867592321088941154398042329242398587120860796900491535854909336793856278978289989252012848863912086930701556819209185055526240801) := rfl
  have hBridge2 : q11EdgeS002G024082P07LogP5 = N3.frac (109800857812609226709472762756894177437574897986332607859313284574142632993429812790838463094596537196943565334001) (1011893337492559225443129391951267794107479054961601470609852626085142568483134774107704967331072267498788205727101542934001) := rfl
  have hBridge3 : q11EdgeS002G024082P07LogY = N3.frac (-201400513401) (1997622742151) := rfl
  have hInt4 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201400513401 : Int) * (-201400513401 : Int) * (3990496619958880632106801 : Int) = (40562166798186380586801 : Int) * 1997622742151 * 1997622742151 := rfl
  have hBridge8 : (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) = N3.frac (40562166798186380586801) (3990496619958880632106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P07LogY ^ 2) = (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) := pow_two q11EdgeS002G024082P07LogY
  have hBridge10 : (q11EdgeS002G024082P07LogY ^ 2) = N3.frac (40562166798186380586801) (3990496619958880632106801) := hBridge9.trans hBridge8
  have hInt11 : (1011893337492559225443129391951267794107479054961601470609852626085142568483134774107704967331072267498788205727101542934001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4037956943022968449867592321088941154398042329242398587120860796900491535854909336793856278978289989252012848863912086930701556819209185055526240801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109800857812609226709472762756894177437574897986332607859313284574142632993429812790838463094596537196943565334001 : Int) * (40562166798186380586801 : Int) * (4037956943022968449867592321088941154398042329242398587120860796900491535854909336793856278978289989252012848863912086930701556819209185055526240801 : Int) = (4453760709179001629693798162554042325525877840038532988328871551364393311754221509856690258002556042524008157845668108109430187937120801 : Int) * 1011893337492559225443129391951267794107479054961601470609852626085142568483134774107704967331072267498788205727101542934001 * 3990496619958880632106801 := rfl
  have hBridge15 : (q11EdgeS002G024082P07LogP5 * (q11EdgeS002G024082P07LogY ^ 2)) = N3.frac (4453760709179001629693798162554042325525877840038532988328871551364393311754221509856690258002556042524008157845668108109430187937120801) (4037956943022968449867592321088941154398042329242398587120860796900491535854909336793856278978289989252012848863912086930701556819209185055526240801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4037956943022968449867592321088941154398042329242398587120860796900491535854909336793856278978289989252012848863912086930701556819209185055526240801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4037956943022968449867592321088941154398042329242398587120860796900491535854909336793856278978289989252012848863912086930701556819209185055526240801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4453760709179001629693798162554042325525877840038532988328871551364393311754221509856690258002556042524008157845668108109430187937120801 : Int) * 4037956943022968449867592321088941154398042329242398587120860796900491535854909336793856278978289989252012848863912086930701556819209185055526240801 = (4453760709179001629693798162554042325525877840038532988328871551364393311754221509856690258002556042524008157845668108109430187937120801 : Int) * 4037956943022968449867592321088941154398042329242398587120860796900491535854909336793856278978289989252012848863912086930701556819209185055526240801 := rfl
  have hBridge19 : (q11EdgeS002G024082P07LogP5 * (q11EdgeS002G024082P07LogY ^ 2)) = q11EdgeS002G024082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P07LogY ^ 2) 5 q11EdgeS002G024082P07LogP5 q11EdgeS002G024082P07LogP6 q11EdgeS002G024082P07LogP5_exact hBridge19
def q11EdgeS002G024082P07LogPositive : QI := ⟨((269830923799 : Rat) / 549755813888), ((539661847601 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G024082P07LogPositive_exact : logPos q11EdgeS002G024082P07LogArgument q11EdgeS002G024082P07LogK = q11EdgeS002G024082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G024082P07LogArgument q11EdgeS002G024082P07LogK q11EdgeS002G024082P07LogDown q11EdgeS002G024082P07LogUp q11EdgeS002G024082P07LogY q11EdgeS002G024082P07LogH0 q11EdgeS002G024082P07LogP6 q11EdgeS002G024082P07LogPositive
    q11EdgeS002G024082P07LogDown_exact q11EdgeS002G024082P07LogUp_exact q11EdgeS002G024082P07LogY_exact q11EdgeS002G024082P07LogH0_exact q11EdgeS002G024082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P07LogDown = N3.frac (898111114375) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G024082P07LogUp = N3.frac (112263889297) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G024082P07LogY = N3.frac (-201400513401) (1997622742151) := rfl
  have hBridge7 : q11EdgeS002G024082P07LogH0 = N3.frac (390907027403783746650665342813449227142613322586690856873774803219565532141325633881888799371025517901970322419636431134017612) (389578934934635301795604815901238100731379436160216566184793261042779888866006888031466412422462822987033459204934094029590385) := rfl
  have hBridge8 : q11EdgeS002G024082P07LogP6 = N3.frac (4453760709179001629693798162554042325525877840038532988328871551364393311754221509856690258002556042524008157845668108109430187937120801) (4037956943022968449867592321088941154398042329242398587120860796900491535854909336793856278978289989252012848863912086930701556819209185055526240801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (898111114375 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 898111114374 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G024082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1997622742151 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1997622742150 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-201400513401 : Int) * 1 < (0 : Int) * 1997622742151 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201400513400 rfl
  have hBridge16 : q11EdgeS002G024082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G024082P07LogY) = N3.frac (201400513401) (1997622742151) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-201400513401) (1997622742151))
  have hInt18 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (389578934934635301795604815901238100731379436160216566184793261042779888866006888031466412422462822987033459204934094029590385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (778231740288392181518063546460172783178977347915224063116083894321303523316427713479071957157014475124210295493747637184621222219003818135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-201400513401 : Int) * (390907027403783746650665342813449227142613322586690856873774803219565532141325633881888799371025517901970322419636431134017612 : Int) * (778231740288392181518063546460172783178977347915224063116083894321303523316427713479071957157014475124210295493747637184621222219003818135 : Int) = (-78728876011180822705423314240866340114168987413781967904050855221278245901426749552534164788916025189328739324780277794154527692576018412 : Int) * 1997622742151 * 389578934934635301795604815901238100731379436160216566184793261042779888866006888031466412422462822987033459204934094029590385 := rfl
  have hBridge22 : (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogH0) = N3.frac (-78728876011180822705423314240866340114168987413781967904050855221278245901426749552534164788916025189328739324780277794154527692576018412) (778231740288392181518063546460172783178977347915224063116083894321303523316427713479071957157014475124210295493747637184621222219003818135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (778231740288392181518063546460172783178977347915224063116083894321303523316427713479071957157014475124210295493747637184621222219003818135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (778231740288392181518063546460172783178977347915224063116083894321303523316427713479071957157014475124210295493747637184621222219003818135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78728876011180822705423314240866340114168987413781967904050855221278245901426749552534164788916025189328739324780277794154527692576018412 : Int) * (778231740288392181518063546460172783178977347915224063116083894321303523316427713479071957157014475124210295493747637184621222219003818135 : Int) = (-157457752022361645410846628481732680228337974827563935808101710442556491802853499105068329577832050378657478649560555588309055385152036824 : Int) * 1 * 778231740288392181518063546460172783178977347915224063116083894321303523316427713479071957157014475124210295493747637184621222219003818135 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogH0)) = N3.frac (-157457752022361645410846628481732680228337974827563935808101710442556491802853499105068329577832050378657478649560555588309055385152036824) (778231740288392181518063546460172783178977347915224063116083894321303523316427713479071957157014475124210295493747637184621222219003818135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4037956943022968449867592321088941154398042329242398587120860796900491535854909336793856278978289989252012848863912086930701556819209185055526240801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8066314621209211502200457545321841495209692791487371439976902017159914983334249525441635978622400904926478224543813588119901133043393385601906338345230358702951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (201400513401 : Int) * (4453760709179001629693798162554042325525877840038532988328871551364393311754221509856690258002556042524008157845668108109430187937120801 : Int) * (8066314621209211502200457545321841495209692791487371439976902017159914983334249525441635978622400904926478224543813588119901133043393385601906338345230358702951 : Int) = (896989693393852781428946636364054577768795764294969497472309471475772155018190860014214799896349935734610030858429803097091611340104046427156354201 : Int) * 1997622742151 * 4037956943022968449867592321088941154398042329242398587120860796900491535854909336793856278978289989252012848863912086930701556819209185055526240801 := rfl
  have hBridge32 : ((-q11EdgeS002G024082P07LogY) * q11EdgeS002G024082P07LogP6) = N3.frac (896989693393852781428946636364054577768795764294969497472309471475772155018190860014214799896349935734610030858429803097091611340104046427156354201) (8066314621209211502200457545321841495209692791487371439976902017159914983334249525441635978622400904926478224543813588119901133043393385601906338345230358702951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1997622742151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-201400513401 : Int) * (-201400513401 : Int) * (3990496619958880632106801 : Int) = (40562166798186380586801 : Int) * 1997622742151 * 1997622742151 := rfl
  have hBridge37 : (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) = N3.frac (40562166798186380586801) (3990496619958880632106801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G024082P07LogY ^ 2) = (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogY) := pow_two q11EdgeS002G024082P07LogY
  have hBridge39 : (q11EdgeS002G024082P07LogY ^ 2) = N3.frac (40562166798186380586801) (3990496619958880632106801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3990496619958880632106801 - (40562166798186380586801 : Int) * 1) * (3990496619958880632106801 : Int) = (3949934453160694251520000 : Int) * 1 * 3990496619958880632106801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G024082P07LogY ^ 2)) = N3.frac (3949934453160694251520000) (3990496619958880632106801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8066314621209211502200457545321841495209692791487371439976902017159914983334249525441635978622400904926478224543813588119901133043393385601906338345230358702951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3990496619958880632106801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7984323022099547534464361700154981474207157669401901977244513963256260204907364401104080617086586725330902983859623560177467773493411740127722382416171499520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3949934453160694251520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (896989693393852781428946636364054577768795764294969497472309471475772155018190860014214799896349935734610030858429803097091611340104046427156354201 : Int) * 3990496619958880632106801 * (7984323022099547534464361700154981474207157669401901977244513963256260204907364401104080617086586725330902983859623560177467773493411740127722382416171499520000 : Int) = (896989693393852781428946636364054577768795764294969497472309471475772155018190860014214799896349935734610030858429803097091611340104046427156354201 : Int) * 8066314621209211502200457545321841495209692791487371439976902017159914983334249525441635978622400904926478224543813588119901133043393385601906338345230358702951 * (3949934453160694251520000 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G024082P07LogY) * q11EdgeS002G024082P07LogP6) / ((1 : Rat) - (q11EdgeS002G024082P07LogY ^ 2))) = N3.frac (896989693393852781428946636364054577768795764294969497472309471475772155018190860014214799896349935734610030858429803097091611340104046427156354201) (7984323022099547534464361700154981474207157669401901977244513963256260204907364401104080617086586725330902983859623560177467773493411740127722382416171499520000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7984323022099547534464361700154981474207157669401901977244513963256260204907364401104080617086586725330902983859623560177467773493411740127722382416171499520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3992161511049773767232180850077490737103578834700950988622256981628130102453682200552040308543293362665451491929811780088733886746705870063861191208085749760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (896989693393852781428946636364054577768795764294969497472309471475772155018190860014214799896349935734610030858429803097091611340104046427156354201 : Int) * (3992161511049773767232180850077490737103578834700950988622256981628130102453682200552040308543293362665451491929811780088733886746705870063861191208085749760000 : Int) = (896989693393852781428946636364054577768795764294969497472309471475772155018190860014214799896349935734610030858429803097091611340104046427156354201 : Int) * 1 * 7984323022099547534464361700154981474207157669401901977244513963256260204907364401104080617086586725330902983859623560177467773493411740127722382416171499520000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G024082P07LogY) * q11EdgeS002G024082P07LogP6) / ((1 : Rat) - (q11EdgeS002G024082P07LogY ^ 2)))) = N3.frac (896989693393852781428946636364054577768795764294969497472309471475772155018190860014214799896349935734610030858429803097091611340104046427156354201) (3992161511049773767232180850077490737103578834700950988622256981628130102453682200552040308543293362665451491929811780088733886746705870063861191208085749760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G024082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G024082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G024082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G024082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((112263889297 : Int) * 1099511627776 - (898111114375 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G024082P07LogUp - q11EdgeS002G024082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (898111114375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (898111114375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (898111114375 : Int) = (1 : Int) * 1099511627776 * (898111114375 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G024082P07LogUp - q11EdgeS002G024082P07LogDown) / q11EdgeS002G024082P07LogDown) = N3.frac (1) (898111114375) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (778231740288392181518063546460172783178977347915224063116083894321303523316427713479071957157014475124210295493747637184621222219003818135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3992161511049773767232180850077490737103578834700950988622256981628130102453682200552040308543293362665451491929811780088733886746705870063861191208085749760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (307396436350832580076877925455966786756975570271973226123913787585366017888933529442507103757833588925239764878595507066832509279496351994917311723022602731520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157457752022361645410846628481732680228337974827563935808101710442556491802853499105068329577832050378657478649560555588309055385152036824 : Int) * 3992161511049773767232180850077490737103578834700950988622256981628130102453682200552040308543293362665451491929811780088733886746705870063861191208085749760000 - (896989693393852781428946636364054577768795764294969497472309471475772155018190860014214799896349935734610030858429803097091611340104046427156354201 : Int) * 778231740288392181518063546460172783178977347915224063116083894321303523316427713479071957157014475124210295493747637184621222219003818135) * (307396436350832580076877925455966786756975570271973226123913787585366017888933529442507103757833588925239764878595507066832509279496351994917311723022602731520000 : Int) = (-62194779963104992730524087529263892553333194276653977040571645684796567337553784779165462731975065129417745917439209766588612668326065235252940926658506836521477 : Int) * 778231740288392181518063546460172783178977347915224063116083894321303523316427713479071957157014475124210295493747637184621222219003818135 * 3992161511049773767232180850077490737103578834700950988622256981628130102453682200552040308543293362665451491929811780088733886746705870063861191208085749760000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P07LogY) * q11EdgeS002G024082P07LogP6) / ((1 : Rat) - (q11EdgeS002G024082P07LogY ^ 2))))) = N3.frac (-62194779963104992730524087529263892553333194276653977040571645684796567337553784779165462731975065129417745917439209766588612668326065235252940926658506836521477) (307396436350832580076877925455966786756975570271973226123913787585366017888933529442507103757833588925239764878595507066832509279496351994917311723022602731520000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G024082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (307396436350832580076877925455966786756975570271973226123913787585366017888933529442507103757833588925239764878595507066832509279496351994917311723022602731520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (234524869042078079282286014904759816556530433862284260653620748585026563941141913942342455869929190769378482725979238179651267455670434566434716585558016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62194779963104992730524087529263892553333194276653977040571645684796567337553784779165462731975065129417745917439209766588612668326065235252940926658506836521477 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 307396436350832580076877925455966786756975570271973226123913787585366017888933529442507103757833588925239764878595507066832509279496351994917311723022602731520000) * (234524869042078079282286014904759816556530433862284260653620748585026563941141913942342455869929190769378482725979238179651267455670434566434716585558016000000000000000000000 : Int) = (115109400335425791525297641846848708707965202946293671693246156073160942537315546073433952828647773490365661865510004381800768521121370297953397048227135198341095583027371047 : Int) * 307396436350832580076877925455966786756975570271973226123913787585366017888933529442507103757833588925239764878595507066832509279496351994917311723022602731520000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P07LogY) * q11EdgeS002G024082P07LogP6) / ((1 : Rat) - (q11EdgeS002G024082P07LogY ^ 2))))) + ((q11EdgeS002G024082P07LogK : Rat) * L2.lo)) = N3.frac (115109400335425791525297641846848708707965202946293671693246156073160942537315546073433952828647773490365661865510004381800768521121370297953397048227135198341095583027371047) (234524869042078079282286014904759816556530433862284260653620748585026563941141913942342455869929190769378482725979238179651267455670434566434716585558016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (778231740288392181518063546460172783178977347915224063116083894321303523316427713479071957157014475124210295493747637184621222219003818135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3992161511049773767232180850077490737103578834700950988622256981628130102453682200552040308543293362665451491929811780088733886746705870063861191208085749760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (307396436350832580076877925455966786756975570271973226123913787585366017888933529442507103757833588925239764878595507066832509279496351994917311723022602731520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157457752022361645410846628481732680228337974827563935808101710442556491802853499105068329577832050378657478649560555588309055385152036824 : Int) * 3992161511049773767232180850077490737103578834700950988622256981628130102453682200552040308543293362665451491929811780088733886746705870063861191208085749760000 + (896989693393852781428946636364054577768795764294969497472309471475772155018190860014214799896349935734610030858429803097091611340104046427156354201 : Int) * 778231740288392181518063546460172783178977347915224063116083894321303523316427713479071957157014475124210295493747637184621222219003818135) * (307396436350832580076877925455966786756975570271973226123913787585366017888933529442507103757833588925239764878595507066832509279496351994917311723022602731520000 : Int) = (-62194779962966856317741434200923834771333129871677582492870220382185831678946515867292661339532876050233708027336079821836414478649113127106564903508724757974523 : Int) * 778231740288392181518063546460172783178977347915224063116083894321303523316427713479071957157014475124210295493747637184621222219003818135 * 3992161511049773767232180850077490737103578834700950988622256981628130102453682200552040308543293362665451491929811780088733886746705870063861191208085749760000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P07LogY) * q11EdgeS002G024082P07LogP6) / ((1 : Rat) - (q11EdgeS002G024082P07LogY ^ 2))))) = N3.frac (-62194779962966856317741434200923834771333129871677582492870220382185831678946515867292661339532876050233708027336079821836414478649113127106564903508724757974523) (307396436350832580076877925455966786756975570271973226123913787585366017888933529442507103757833588925239764878595507066832509279496351994917311723022602731520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (307396436350832580076877925455966786756975570271973226123913787585366017888933529442507103757833588925239764878595507066832509279496351994917311723022602731520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (898111114375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (307396436350832580076877925455966786756975570271973226123913787585366017888933529442507103757833588925239764878595507066832509279496351994917311723022602731520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62194779962966856317741434200923834771333129871677582492870220382185831678946515867292661339532876050233708027336079821836414478649113127106564903508724757974523 : Int) * 898111114375 + (1 : Int) * 307396436350832580076877925455966786756975570271973226123913787585366017888933529442507103757833588925239764878595507066832509279496351994917311723022602731520000) * (307396436350832580076877925455966786756975570271973226123913787585366017888933529442507103757833588925239764878595507066832509279496351994917311723022602731520000 : Int) = (-62194779962624586378720858454052315686246797079842650614570500586310419692749798427422337577465351192744290779831993933122467109772546428756160300773215590567419 : Int) * 307396436350832580076877925455966786756975570271973226123913787585366017888933529442507103757833588925239764878595507066832509279496351994917311723022602731520000 * 898111114375 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P07LogY) * q11EdgeS002G024082P07LogP6) / ((1 : Rat) - (q11EdgeS002G024082P07LogY ^ 2))))) + ((q11EdgeS002G024082P07LogUp - q11EdgeS002G024082P07LogDown) / q11EdgeS002G024082P07LogDown)) = N3.frac (-62194779962624586378720858454052315686246797079842650614570500586310419692749798427422337577465351192744290779831993933122467109772546428756160300773215590567419) (307396436350832580076877925455966786756975570271973226123913787585366017888933529442507103757833588925239764878595507066832509279496351994917311723022602731520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G024082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (307396436350832580076877925455966786756975570271973226123913787585366017888933529442507103757833588925239764878595507066832509279496351994917311723022602731520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (234524869042078079282286014904759816556530433862284260653620748585026563941141913942342455869929190769378482725979238179651267455670434566434716585558016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62194779962624586378720858454052315686246797079842650614570500586310419692749798427422337577465351192744290779831993933122467109772546428756160300773215590567419 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 307396436350832580076877925455966786756975570271973226123913787585366017888933529442507103757833588925239764878595507066832509279496351994917311723022602731520000) * (234524869042078079282286014904759816556530433862284260653620748585026563941141913942342455869929190769378482725979238179651267455670434566434716585558016000000000000000000000 : Int) = (115109400335792312484854698664141806735891285650660197887061860929086022547483926917037843188448987682653841065770204441608649169491818840406104823468824955077069179007460313 : Int) * 307396436350832580076877925455966786756975570271973226123913787585366017888933529442507103757833588925239764878595507066832509279496351994917311723022602731520000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P07LogY) * q11EdgeS002G024082P07LogP6) / ((1 : Rat) - (q11EdgeS002G024082P07LogY ^ 2))))) + ((q11EdgeS002G024082P07LogUp - q11EdgeS002G024082P07LogDown) / q11EdgeS002G024082P07LogDown)) + ((q11EdgeS002G024082P07LogK : Rat) * L2.hi)) = N3.frac (115109400335792312484854698664141806735891285650660197887061860929086022547483926917037843188448987682653841065770204441608649169491818840406104823468824955077069179007460313) (234524869042078079282286014904759816556530433862284260653620748585026563941141913942342455869929190769378482725979238179651267455670434566434716585558016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (234524869042078079282286014904759816556530433862284260653620748585026563941141913942342455869929190769378482725979238179651267455670434566434716585558016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (539661847598 : Int) * 234524869042078079282286014904759816556530433862284260653620748585026563941141913942342455869929190769378482725979238179651267455670434566434716585558016000000000000000000000 ≤ (115109400335425791525297641846848708707965202946293671693246156073160942537315546073433952828647773490365661865510004381800768521121370297953397048227135198341095583027371047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196403767179639473343630000173721957608678876560426919672856380444085880509244925849745575314290821154630480427550344336382813256674481673318038521997051369628497848903401472 rfl
  have hInt115 : (115109400335425791525297641846848708707965202946293671693246156073160942537315546073433952828647773490365661865510004381800768521121370297953397048227135198341095583027371047 : Int) * 1099511627776 < ((539661847598 : Int)+1) * 234524869042078079282286014904759816556530433862284260653620748585026563941141913942342455869929190769378482725979238179651267455670434566434716585558016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38121101862438605938656014731037858947851557301857340980764368140940683431896988092596880555638369614748002298428893843268454198995952893116678063560964630371502151096598527 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P07LogY) * q11EdgeS002G024082P07LogP6) / ((1 : Rat) - (q11EdgeS002G024082P07LogY ^ 2))))) + ((q11EdgeS002G024082P07LogK : Rat) * L2.lo))) = N3.frac (539661847598) 1099511627776 := root129_rdn_cert (539661847598 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (234524869042078079282286014904759816556530433862284260653620748585026563941141913942342455869929190769378482725979238179651267455670434566434716585558016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((539661847601 : Int)-1) * 234524869042078079282286014904759816556530433862284260653620748585026563941141913942342455869929190769378482725979238179651267455670434566434716585558016000000000000000000000 < (115109400335792312484854698664141806735891285650660197887061860929086022547483926917037843188448987682653841065770204441608649169491818840406104823468824955077069179007460313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130348085952084319908710009139145024180857407124705709056587163557307805824170665636327995918441418177151965482367273499602437112756977995290461596436808541852616794348453887 rfl
  have hInt119 : (115109400335792312484854698664141806735891285650660197887061860929086022547483926917037843188448987682653841065770204441608649169491818840406104823468824955077069179007460313 : Int) * 1099511627776 ≤ (539661847601 : Int) * 234524869042078079282286014904759816556530433862284260653620748585026563941141913942342455869929190769378482725979238179651267455670434566434716585558016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104176783089993759373576005765614792375673026737578551597033585027718758116971248306014459951487772592226517243611964680048830342913456571144254989121207458147383205651546112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P07LogY) * q11EdgeS002G024082P07LogP6) / ((1 : Rat) - (q11EdgeS002G024082P07LogY ^ 2))))) + ((q11EdgeS002G024082P07LogUp - q11EdgeS002G024082P07LogDown) / q11EdgeS002G024082P07LogDown)) + ((q11EdgeS002G024082P07LogK : Rat) * L2.hi))) = N3.frac (539661847601) 1099511627776 := root129_rup_cert (539661847601 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G024082P07LogPositive.lo = N3.frac (269830923799) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G024082P07LogPositive.hi = N3.frac (539661847601) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (539661847598 : Int) * 549755813888 = (269830923799 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P07LogY) * q11EdgeS002G024082P07LogP6) / ((1 : Rat) - (q11EdgeS002G024082P07LogY ^ 2))))) + ((q11EdgeS002G024082P07LogK : Rat) * L2.lo))) = q11EdgeS002G024082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (539661847601 : Int) * 1099511627776 = (539661847601 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G024082P07LogY * q11EdgeS002G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P07LogY) * q11EdgeS002G024082P07LogP6) / ((1 : Rat) - (q11EdgeS002G024082P07LogY ^ 2))))) + ((q11EdgeS002G024082P07LogUp - q11EdgeS002G024082P07LogDown) / q11EdgeS002G024082P07LogDown)) + ((q11EdgeS002G024082P07LogK : Rat) * L2.hi))) = q11EdgeS002G024082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G024082P07LogValue : QI := ⟨((269830923799 : Rat) / 549755813888), ((539661847601 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G024082P07LogValue_exact : logI q11EdgeS002G024082P07LogArgument = q11EdgeS002G024082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G024082P07LogArgument q11EdgeS002G024082P07LogK q11EdgeS002G024082P07LogPositive q11EdgeS002G024082P07LogValue q11EdgeS002G024082P07LogK_exact q11EdgeS002G024082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P07LogArgument = N3.frac (64640716762638602031832223446500884809) (39568166216113086351250446240000390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39568166216113086351250446240000390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39568166216113086351250446240000390624 rfl
  have hInt7 : (0 : Int) * 39568166216113086351250446240000390625 < (64640716762638602031832223446500884809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64640716762638602031832223446500884808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G024082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082P07LogPositive.lo = N3.frac (269830923799) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G024082P07LogPositive.hi = N3.frac (539661847601) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G024082P07LogValue.lo = N3.frac (269830923799) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G024082P07LogValue.hi = N3.frac (539661847601) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (269830923799 : Int) * 549755813888 = (269830923799 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G024082P07LogPositive.lo = q11EdgeS002G024082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (539661847601 : Int) * 1099511627776 = (539661847601 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G024082P07LogPositive.hi = q11EdgeS002G024082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G024082P07AtanMagnitude : Rat := ((7957329829446302947 : Rat) / 1149616783125000000)
def q11EdgeS002G024082P07AtanReduced : Rat := ((1149616783125000000 : Rat) / 7957329829446302947)
def q11EdgeS002G024082P07AtanRatio : Rat := ((-3358862696946302947 : Rat) / 32978936100910211788)
def q11EdgeS002G024082P07AtanDown : Rat := ((-111983860853 : Rat) / 1099511627776)
def q11EdgeS002G024082P07AtanUp : Rat := ((-27995965213 : Rat) / 274877906944)
def q11EdgeS002G024082P07AtanIndex : Nat := 1
theorem q11EdgeS002G024082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G024082P07AtanArgument = q11EdgeS002G024082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G024082P07AtanArgument = N3.frac (7957329829446302947) (1149616783125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1149616783125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1149616783124999999 rfl
  have hInt5 : (0 : Int) * 1149616783125000000 ≤ (7957329829446302947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7957329829446302947 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G024082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G024082P07AtanMagnitude = N3.frac (7957329829446302947) (1149616783125000000) := rfl
  have hInt8 : (1149616783125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1149616783125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7957329829446302947 : Int) * 1149616783125000000 = (7957329829446302947 : Int) * 1149616783125000000 := rfl
  have hBridge11 : q11EdgeS002G024082P07AtanArgument = q11EdgeS002G024082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G024082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G024082P07AtanMagnitude = q11EdgeS002G024082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G024082P07AtanMagnitude = N3.frac (7957329829446302947) (1149616783125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1149616783125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1149616783124999999 rfl
  have hInt5 : (1 : Int) * 1149616783125000000 < (7957329829446302947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6807713046321302946 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G024082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1149616783125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7957329829446302947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7957329829446302947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1149616783125000000 * (7957329829446302947 : Int) = (1149616783125000000 : Int) * 1 * (7957329829446302947 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G024082P07AtanMagnitude) = N3.frac (1149616783125000000) (7957329829446302947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G024082P07AtanReduced = N3.frac (1149616783125000000) (7957329829446302947) := rfl
  have hInt14 : (7957329829446302947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7957329829446302947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1149616783125000000 : Int) * 7957329829446302947 = (1149616783125000000 : Int) * 7957329829446302947 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G024082P07AtanMagnitude) = q11EdgeS002G024082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G024082P07AtanIndex_exact : atIdx q11EdgeS002G024082P07AtanReduced = q11EdgeS002G024082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G024082P07AtanReduced = N3.frac (1149616783125000000) (7957329829446302947) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7957329829446302947 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7957329829446302946 rfl
  have hInt12 : (1 : Int) * 7957329829446302947 ≤ (1149616783125000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1239604435553697053 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G024082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (7957329829446302947 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7957329829446302946 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1149616783125000000 : Int) * 8 < (3 : Int) * 7957329829446302947 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14675055223338908840 rfl
  have hBridge25 : q11EdgeS002G024082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G024082P07AtanIndex]
theorem q11EdgeS002G024082P07AtanRatio_exact : (q11EdgeS002G024082P07AtanReduced - (q11EdgeS002G024082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G024082P07AtanReduced * ((q11EdgeS002G024082P07AtanIndex : Rat) / 4)) = q11EdgeS002G024082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G024082P07AtanReduced = N3.frac (1149616783125000000) (7957329829446302947) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G024082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G024082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G024082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G024082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7957329829446302947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31829319317785211788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1149616783125000000 : Int) * 4 - (1 : Int) * 7957329829446302947) * (31829319317785211788 : Int) = (-3358862696946302947 : Int) * 7957329829446302947 * 4 := rfl
  have hBridge16 : (q11EdgeS002G024082P07AtanReduced - ((q11EdgeS002G024082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3358862696946302947) (31829319317785211788) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7957329829446302947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7957329829446302947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1149616783125000000 : Int) * (1 : Int) * (7957329829446302947 : Int) = (287404195781250000 : Int) * 7957329829446302947 * 4 := rfl
  have hBridge22 : (q11EdgeS002G024082P07AtanReduced * ((q11EdgeS002G024082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (287404195781250000) (7957329829446302947) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7957329829446302947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7957329829446302947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7957329829446302947 + (287404195781250000 : Int) * 1) * (7957329829446302947 : Int) = (8244734025227552947 : Int) * 1 * 7957329829446302947 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G024082P07AtanReduced * ((q11EdgeS002G024082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8244734025227552947) (7957329829446302947) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31829319317785211788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7957329829446302947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32978936100910211788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8244734025227552947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3358862696946302947 : Int) * 7957329829446302947 * (32978936100910211788 : Int) = (-3358862696946302947 : Int) * 31829319317785211788 * (8244734025227552947 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082P07AtanReduced - ((q11EdgeS002G024082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082P07AtanReduced * ((q11EdgeS002G024082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3358862696946302947) (32978936100910211788) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G024082P07AtanRatio = N3.frac (-3358862696946302947) (32978936100910211788) := rfl
  have hInt35 : (32978936100910211788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (32978936100910211788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3358862696946302947 : Int) * 32978936100910211788 = (-3358862696946302947 : Int) * 32978936100910211788 := rfl
  have hBridge38 : ((q11EdgeS002G024082P07AtanReduced - ((q11EdgeS002G024082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082P07AtanReduced * ((q11EdgeS002G024082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G024082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G024082P07AtanDown_exact : rdn q11EdgeS002G024082P07AtanRatio = q11EdgeS002G024082P07AtanDown := by
  have hBridge1 : q11EdgeS002G024082P07AtanRatio = N3.frac (-3358862696946302947) (32978936100910211788) := rfl
  have hInt2 : 0 < (32978936100910211788 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-111983860853 : Int) * 32978936100910211788 ≤ (-3358862696946302947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8792585792956479292 rfl
  have hInt4 : (-3358862696946302947 : Int) * 1099511627776 < ((-111983860853 : Int)+1) * 32978936100910211788 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24186350307953732495 rfl
  have hBridge5 : (rdn q11EdgeS002G024082P07AtanRatio) = N3.frac (-111983860853) 1099511627776 := root129_rdn_cert (-111983860853 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082P07AtanDown = N3.frac (-111983860853) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111983860853 : Int) * 1099511627776 = (-111983860853 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G024082P07AtanRatio) = q11EdgeS002G024082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G024082P07AtanUp_exact : rup q11EdgeS002G024082P07AtanRatio = q11EdgeS002G024082P07AtanUp := by
  have hBridge1 : q11EdgeS002G024082P07AtanRatio = N3.frac (-3358862696946302947) (32978936100910211788) := rfl
  have hInt2 : 0 < (32978936100910211788 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-111983860852 : Int)-1) * 32978936100910211788 < (-3358862696946302947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8792585792956479291 rfl
  have hInt4 : (-3358862696946302947 : Int) * 1099511627776 ≤ (-111983860852 : Int) * 32978936100910211788 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24186350307953732496 rfl
  have hBridge5 : (rup q11EdgeS002G024082P07AtanRatio) = N3.frac (-111983860852) 1099511627776 := root129_rup_cert (-111983860852 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082P07AtanUp = N3.frac (-27995965213) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111983860852 : Int) * 274877906944 = (-27995965213 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G024082P07AtanRatio) = q11EdgeS002G024082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G024082P07AtanH0 : Rat := ((8916749021410116529106589585513578485675837706379334934634513295485832957689358353377291682855499070921642489116740492069373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G024082P07AtanH1 : Rat := ((2451823124774229529003686504927535974409917820743095605672739357574196060614680576529398135862479963 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G024082P07AtanH2 : Rat := ((1215425332089616026962705428122746438163132337205853975279016878035735529613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G024082P07AtanH3 : Rat := ((143531219114997769854095212594894853759540073842959 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G024082P07AtanH4 : Rat := ((13185320549937024328779455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G024082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082P07AtanP1 : Rat := ((12540385091544065887609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G024082P07AtanP2 : Rat := ((157261258244220669772283178164897769019736881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G024082P07AtanP3 : Rat := ((1972116738363286210179524420083302445389054659703708179000898207529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G024082P07AtanP4 : Rat := ((24731103344555463575627387804922499649050855679803056798122738592662132288226522471608161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G024082P07AtanP5 : Rat := ((310137559679498921139096721847929514654545304778810768077217597026692615044888199731367994167298529616113177049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G024082P07AtanP6 : Rat := ((3889244429732646275691229057958649806117421909541643372956585400465760432926079872543079844855182243650572848191194166158765152285841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G024082P07AtanH6_exact : hsum (-q11EdgeS002G024082P07AtanDown ^ 2) 6 0 = q11EdgeS002G024082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G024082P07AtanDown = N3.frac (-111983860853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111983860853 : Int) * (-111983860853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12540385091544065887609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P07AtanDown ^ 2) = (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) := pow_two q11EdgeS002G024082P07AtanDown
  have hBridge8 : (q11EdgeS002G024082P07AtanDown ^ 2) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P07AtanDown ^ 2)) = N3.frac (-12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G024082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G024082P07AtanH5_exact : hsum (-q11EdgeS002G024082P07AtanDown ^ 2) 5 1 = q11EdgeS002G024082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G024082P07AtanDown = N3.frac (-111983860853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111983860853 : Int) * (-111983860853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12540385091544065887609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P07AtanDown ^ 2) = (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) := pow_two q11EdgeS002G024082P07AtanDown
  have hBridge8 : (q11EdgeS002G024082P07AtanDown ^ 2) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P07AtanDown ^ 2)) = N3.frac (-12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12540385091544065887609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P07AtanDown ^ 2)) * q11EdgeS002G024082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082P07AtanDown ^ 2)) * q11EdgeS002G024082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082P07AtanDown ^ 2)) * q11EdgeS002G024082P07AtanH6)) = q11EdgeS002G024082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P07AtanDown ^ 2) 5 0 q11EdgeS002G024082P07AtanH6 q11EdgeS002G024082P07AtanH5 q11EdgeS002G024082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_08e3cc7f55ff398e : q11EdgeS002G024082P07AtanH4 = N3.frac (13185320549937024328779455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G024082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P07AtanH4_exact : hsum (-q11EdgeS002G024082P07AtanDown ^ 2) 4 2 = q11EdgeS002G024082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G024082P07AtanDown = N3.frac (-111983860853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111983860853 : Int) * (-111983860853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12540385091544065887609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P07AtanDown ^ 2) = (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) := pow_two q11EdgeS002G024082P07AtanDown
  have hBridge8 : (q11EdgeS002G024082P07AtanDown ^ 2) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P07AtanDown ^ 2)) = N3.frac (-12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P07AtanH4 = N3.frac (13185320549937024328779455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_08e3cc7f55ff398e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12540385091544065887609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12540385091544065887609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P07AtanDown ^ 2)) * q11EdgeS002G024082P07AtanH5) = N3.frac (-12540385091544065887609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12540385091544065887609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13185320549937024328779455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082P07AtanDown ^ 2)) * q11EdgeS002G024082P07AtanH5)) = N3.frac (13185320549937024328779455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13185320549937024328779455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13185320549937024328779455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082P07AtanDown ^ 2)) * q11EdgeS002G024082P07AtanH5)) = q11EdgeS002G024082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P07AtanDown ^ 2) 4 1 q11EdgeS002G024082P07AtanH5 q11EdgeS002G024082P07AtanH4 q11EdgeS002G024082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a0a866eed4e09fe9 : q11EdgeS002G024082P07AtanH3 = N3.frac (143531219114997769854095212594894853759540073842959) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G024082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P07AtanH3_exact : hsum (-q11EdgeS002G024082P07AtanDown ^ 2) 3 3 = q11EdgeS002G024082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G024082P07AtanDown = N3.frac (-111983860853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111983860853 : Int) * (-111983860853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12540385091544065887609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P07AtanDown ^ 2) = (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) := pow_two q11EdgeS002G024082P07AtanDown
  have hBridge8 : (q11EdgeS002G024082P07AtanDown ^ 2) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P07AtanDown ^ 2)) = N3.frac (-12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P07AtanH3 = N3.frac (143531219114997769854095212594894853759540073842959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a0a866eed4e09fe9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P07AtanH4 = N3.frac (13185320549937024328779455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_08e3cc7f55ff398e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12540385091544065887609 : Int) * (13185320549937024328779455 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-165348997251659864009940834859595026628178273095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P07AtanDown ^ 2)) * q11EdgeS002G024082P07AtanH4) = N3.frac (-165348997251659864009940834859595026628178273095) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-165348997251659864009940834859595026628178273095 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143531219114997769854095212594894853759540073842959 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082P07AtanDown ^ 2)) * q11EdgeS002G024082P07AtanH4)) = N3.frac (143531219114997769854095212594894853759540073842959) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143531219114997769854095212594894853759540073842959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143531219114997769854095212594894853759540073842959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082P07AtanDown ^ 2)) * q11EdgeS002G024082P07AtanH4)) = q11EdgeS002G024082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P07AtanDown ^ 2) 3 2 q11EdgeS002G024082P07AtanH4 q11EdgeS002G024082P07AtanH3 q11EdgeS002G024082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_16f5075357296624 : q11EdgeS002G024082P07AtanH2 = N3.frac (1215425332089616026962705428122746438163132337205853975279016878035735529613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G024082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P07AtanH2_exact : hsum (-q11EdgeS002G024082P07AtanDown ^ 2) 2 4 = q11EdgeS002G024082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G024082P07AtanDown = N3.frac (-111983860853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111983860853 : Int) * (-111983860853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12540385091544065887609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P07AtanDown ^ 2) = (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) := pow_two q11EdgeS002G024082P07AtanDown
  have hBridge8 : (q11EdgeS002G024082P07AtanDown ^ 2) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P07AtanDown ^ 2)) = N3.frac (-12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P07AtanH2 = N3.frac (1215425332089616026962705428122746438163132337205853975279016878035735529613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16f5075357296624
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P07AtanH3 = N3.frac (143531219114997769854095212594894853759540073842959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a0a866eed4e09fe9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12540385091544065887609 : Int) * (143531219114997769854095212594894853759540073842959 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1799936760360862687703947978419218661062800665789992539851243892009995031 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P07AtanDown ^ 2)) * q11EdgeS002G024082P07AtanH3) = N3.frac (-1799936760360862687703947978419218661062800665789992539851243892009995031) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1799936760360862687703947978419218661062800665789992539851243892009995031 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215425332089616026962705428122746438163132337205853975279016878035735529613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082P07AtanDown ^ 2)) * q11EdgeS002G024082P07AtanH3)) = N3.frac (1215425332089616026962705428122746438163132337205853975279016878035735529613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215425332089616026962705428122746438163132337205853975279016878035735529613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215425332089616026962705428122746438163132337205853975279016878035735529613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082P07AtanDown ^ 2)) * q11EdgeS002G024082P07AtanH3)) = q11EdgeS002G024082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P07AtanDown ^ 2) 2 3 q11EdgeS002G024082P07AtanH3 q11EdgeS002G024082P07AtanH2 q11EdgeS002G024082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_75f155b000026939 : q11EdgeS002G024082P07AtanH1 = N3.frac (2451823124774229529003686504927535974409917820743095605672739357574196060614680576529398135862479963) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G024082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P07AtanH1_exact : hsum (-q11EdgeS002G024082P07AtanDown ^ 2) 1 5 = q11EdgeS002G024082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G024082P07AtanDown = N3.frac (-111983860853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111983860853 : Int) * (-111983860853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12540385091544065887609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P07AtanDown ^ 2) = (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) := pow_two q11EdgeS002G024082P07AtanDown
  have hBridge8 : (q11EdgeS002G024082P07AtanDown ^ 2) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P07AtanDown ^ 2)) = N3.frac (-12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P07AtanH1 = N3.frac (2451823124774229529003686504927535974409917820743095605672739357574196060614680576529398135862479963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_75f155b000026939
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P07AtanH2 = N3.frac (1215425332089616026962705428122746438163132337205853975279016878035735529613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16f5075357296624
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12540385091544065887609 : Int) * (1215425332089616026962705428122746438163132337205853975279016878035735529613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15241901714421616162563565698296717956205902578838343616093699460467722661959258747123074549265317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P07AtanDown ^ 2)) * q11EdgeS002G024082P07AtanH2) = N3.frac (-15241901714421616162563565698296717956205902578838343616093699460467722661959258747123074549265317) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15241901714421616162563565698296717956205902578838343616093699460467722661959258747123074549265317 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451823124774229529003686504927535974409917820743095605672739357574196060614680576529398135862479963 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082P07AtanDown ^ 2)) * q11EdgeS002G024082P07AtanH2)) = N3.frac (2451823124774229529003686504927535974409917820743095605672739357574196060614680576529398135862479963) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451823124774229529003686504927535974409917820743095605672739357574196060614680576529398135862479963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451823124774229529003686504927535974409917820743095605672739357574196060614680576529398135862479963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082P07AtanDown ^ 2)) * q11EdgeS002G024082P07AtanH2)) = q11EdgeS002G024082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P07AtanDown ^ 2) 1 4 q11EdgeS002G024082P07AtanH2 q11EdgeS002G024082P07AtanH1 q11EdgeS002G024082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7b488d4dc6a95de6 : q11EdgeS002G024082P07AtanH0 = N3.frac (8916749021410116529106589585513578485675837706379334934634513295485832957689358353377291682855499070921642489116740492069373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G024082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P07AtanH0_exact : hsum (-q11EdgeS002G024082P07AtanDown ^ 2) 0 6 = q11EdgeS002G024082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G024082P07AtanDown = N3.frac (-111983860853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111983860853 : Int) * (-111983860853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12540385091544065887609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P07AtanDown ^ 2) = (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) := pow_two q11EdgeS002G024082P07AtanDown
  have hBridge8 : (q11EdgeS002G024082P07AtanDown ^ 2) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P07AtanDown ^ 2)) = N3.frac (-12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P07AtanH0 = N3.frac (8916749021410116529106589585513578485675837706379334934634513295485832957689358353377291682855499070921642489116740492069373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7b488d4dc6a95de6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P07AtanH1 = N3.frac (2451823124774229529003686504927535974409917820743095605672739357574196060614680576529398135862479963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_75f155b000026939
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12540385091544065887609 : Int) * (2451823124774229529003686504927535974409917820743095605672739357574196060614680576529398135862479963 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-30746806161021734051170345476857658876592865773924537323721374927511052598996386014429466260178515003762001768829572478467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P07AtanDown ^ 2)) * q11EdgeS002G024082P07AtanH1) = N3.frac (-30746806161021734051170345476857658876592865773924537323721374927511052598996386014429466260178515003762001768829572478467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-30746806161021734051170345476857658876592865773924537323721374927511052598996386014429466260178515003762001768829572478467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8916749021410116529106589585513578485675837706379334934634513295485832957689358353377291682855499070921642489116740492069373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082P07AtanDown ^ 2)) * q11EdgeS002G024082P07AtanH1)) = N3.frac (8916749021410116529106589585513578485675837706379334934634513295485832957689358353377291682855499070921642489116740492069373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8916749021410116529106589585513578485675837706379334934634513295485832957689358353377291682855499070921642489116740492069373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8916749021410116529106589585513578485675837706379334934634513295485832957689358353377291682855499070921642489116740492069373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082P07AtanDown ^ 2)) * q11EdgeS002G024082P07AtanH1)) = q11EdgeS002G024082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P07AtanDown ^ 2) 0 5 q11EdgeS002G024082P07AtanH1 q11EdgeS002G024082P07AtanH0 q11EdgeS002G024082P07AtanH1_exact hBridge33
theorem q11EdgeS002G024082P07AtanP0_exact : (q11EdgeS002G024082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G024082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G024082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b25b74b5ab2541ad : q11EdgeS002G024082P07AtanP1 = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G024082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P07AtanP1_exact : (q11EdgeS002G024082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G024082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G024082P07AtanP1 = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b25b74b5ab2541ad
  have hBridge2 : q11EdgeS002G024082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082P07AtanDown = N3.frac (-111983860853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111983860853 : Int) * (-111983860853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12540385091544065887609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P07AtanDown ^ 2) = (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) := pow_two q11EdgeS002G024082P07AtanDown
  have hBridge10 : (q11EdgeS002G024082P07AtanDown ^ 2) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12540385091544065887609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12540385091544065887609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P07AtanP0 * (q11EdgeS002G024082P07AtanDown ^ 2)) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12540385091544065887609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12540385091544065887609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P07AtanP0 * (q11EdgeS002G024082P07AtanDown ^ 2)) = q11EdgeS002G024082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P07AtanDown ^ 2) 0 q11EdgeS002G024082P07AtanP0 q11EdgeS002G024082P07AtanP1 q11EdgeS002G024082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8d80de63544da776 : q11EdgeS002G024082P07AtanP2 = N3.frac (157261258244220669772283178164897769019736881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G024082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P07AtanP2_exact : (q11EdgeS002G024082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G024082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G024082P07AtanP2 = N3.frac (157261258244220669772283178164897769019736881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8d80de63544da776
  have hBridge2 : q11EdgeS002G024082P07AtanP1 = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b25b74b5ab2541ad
  have hBridge3 : q11EdgeS002G024082P07AtanDown = N3.frac (-111983860853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111983860853 : Int) * (-111983860853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12540385091544065887609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P07AtanDown ^ 2) = (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) := pow_two q11EdgeS002G024082P07AtanDown
  have hBridge10 : (q11EdgeS002G024082P07AtanDown ^ 2) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12540385091544065887609 : Int) * (12540385091544065887609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (157261258244220669772283178164897769019736881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P07AtanP1 * (q11EdgeS002G024082P07AtanDown ^ 2)) = N3.frac (157261258244220669772283178164897769019736881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157261258244220669772283178164897769019736881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (157261258244220669772283178164897769019736881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P07AtanP1 * (q11EdgeS002G024082P07AtanDown ^ 2)) = q11EdgeS002G024082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P07AtanDown ^ 2) 1 q11EdgeS002G024082P07AtanP1 q11EdgeS002G024082P07AtanP2 q11EdgeS002G024082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fbd8961a25077476 : q11EdgeS002G024082P07AtanP3 = N3.frac (1972116738363286210179524420083302445389054659703708179000898207529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G024082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P07AtanP3_exact : (q11EdgeS002G024082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G024082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G024082P07AtanP3 = N3.frac (1972116738363286210179524420083302445389054659703708179000898207529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fbd8961a25077476
  have hBridge2 : q11EdgeS002G024082P07AtanP2 = N3.frac (157261258244220669772283178164897769019736881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8d80de63544da776
  have hBridge3 : q11EdgeS002G024082P07AtanDown = N3.frac (-111983860853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111983860853 : Int) * (-111983860853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12540385091544065887609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P07AtanDown ^ 2) = (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) := pow_two q11EdgeS002G024082P07AtanDown
  have hBridge10 : (q11EdgeS002G024082P07AtanDown ^ 2) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (157261258244220669772283178164897769019736881 : Int) * (12540385091544065887609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1972116738363286210179524420083302445389054659703708179000898207529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P07AtanP2 * (q11EdgeS002G024082P07AtanDown ^ 2)) = N3.frac (1972116738363286210179524420083302445389054659703708179000898207529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1972116738363286210179524420083302445389054659703708179000898207529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1972116738363286210179524420083302445389054659703708179000898207529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P07AtanP2 * (q11EdgeS002G024082P07AtanDown ^ 2)) = q11EdgeS002G024082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P07AtanDown ^ 2) 2 q11EdgeS002G024082P07AtanP2 q11EdgeS002G024082P07AtanP3 q11EdgeS002G024082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_900a410125b10918 : q11EdgeS002G024082P07AtanP4 = N3.frac (24731103344555463575627387804922499649050855679803056798122738592662132288226522471608161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G024082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P07AtanP4_exact : (q11EdgeS002G024082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G024082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G024082P07AtanP4 = N3.frac (24731103344555463575627387804922499649050855679803056798122738592662132288226522471608161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_900a410125b10918
  have hBridge2 : q11EdgeS002G024082P07AtanP3 = N3.frac (1972116738363286210179524420083302445389054659703708179000898207529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fbd8961a25077476
  have hBridge3 : q11EdgeS002G024082P07AtanDown = N3.frac (-111983860853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111983860853 : Int) * (-111983860853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12540385091544065887609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P07AtanDown ^ 2) = (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) := pow_two q11EdgeS002G024082P07AtanDown
  have hBridge10 : (q11EdgeS002G024082P07AtanDown ^ 2) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1972116738363286210179524420083302445389054659703708179000898207529 : Int) * (12540385091544065887609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (24731103344555463575627387804922499649050855679803056798122738592662132288226522471608161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P07AtanP3 * (q11EdgeS002G024082P07AtanDown ^ 2)) = N3.frac (24731103344555463575627387804922499649050855679803056798122738592662132288226522471608161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24731103344555463575627387804922499649050855679803056798122738592662132288226522471608161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (24731103344555463575627387804922499649050855679803056798122738592662132288226522471608161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P07AtanP3 * (q11EdgeS002G024082P07AtanDown ^ 2)) = q11EdgeS002G024082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P07AtanDown ^ 2) 3 q11EdgeS002G024082P07AtanP3 q11EdgeS002G024082P07AtanP4 q11EdgeS002G024082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_739f87aad811ca7a : q11EdgeS002G024082P07AtanP5 = N3.frac (310137559679498921139096721847929514654545304778810768077217597026692615044888199731367994167298529616113177049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G024082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P07AtanP5_exact : (q11EdgeS002G024082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G024082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G024082P07AtanP5 = N3.frac (310137559679498921139096721847929514654545304778810768077217597026692615044888199731367994167298529616113177049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_739f87aad811ca7a
  have hBridge2 : q11EdgeS002G024082P07AtanP4 = N3.frac (24731103344555463575627387804922499649050855679803056798122738592662132288226522471608161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_900a410125b10918
  have hBridge3 : q11EdgeS002G024082P07AtanDown = N3.frac (-111983860853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111983860853 : Int) * (-111983860853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12540385091544065887609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P07AtanDown ^ 2) = (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) := pow_two q11EdgeS002G024082P07AtanDown
  have hBridge10 : (q11EdgeS002G024082P07AtanDown ^ 2) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24731103344555463575627387804922499649050855679803056798122738592662132288226522471608161 : Int) * (12540385091544065887609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (310137559679498921139096721847929514654545304778810768077217597026692615044888199731367994167298529616113177049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P07AtanP4 * (q11EdgeS002G024082P07AtanDown ^ 2)) = N3.frac (310137559679498921139096721847929514654545304778810768077217597026692615044888199731367994167298529616113177049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (310137559679498921139096721847929514654545304778810768077217597026692615044888199731367994167298529616113177049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (310137559679498921139096721847929514654545304778810768077217597026692615044888199731367994167298529616113177049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P07AtanP4 * (q11EdgeS002G024082P07AtanDown ^ 2)) = q11EdgeS002G024082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P07AtanDown ^ 2) 4 q11EdgeS002G024082P07AtanP4 q11EdgeS002G024082P07AtanP5 q11EdgeS002G024082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ace2ad6386877f71 : q11EdgeS002G024082P07AtanP6 = N3.frac (3889244429732646275691229057958649806117421909541643372956585400465760432926079872543079844855182243650572848191194166158765152285841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G024082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P07AtanP6_exact : (q11EdgeS002G024082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G024082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G024082P07AtanP6 = N3.frac (3889244429732646275691229057958649806117421909541643372956585400465760432926079872543079844855182243650572848191194166158765152285841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ace2ad6386877f71
  have hBridge2 : q11EdgeS002G024082P07AtanP5 = N3.frac (310137559679498921139096721847929514654545304778810768077217597026692615044888199731367994167298529616113177049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_739f87aad811ca7a
  have hBridge3 : q11EdgeS002G024082P07AtanDown = N3.frac (-111983860853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111983860853 : Int) * (-111983860853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12540385091544065887609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P07AtanDown ^ 2) = (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanDown) := pow_two q11EdgeS002G024082P07AtanDown
  have hBridge10 : (q11EdgeS002G024082P07AtanDown ^ 2) = N3.frac (12540385091544065887609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (310137559679498921139096721847929514654545304778810768077217597026692615044888199731367994167298529616113177049 : Int) * (12540385091544065887609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3889244429732646275691229057958649806117421909541643372956585400465760432926079872543079844855182243650572848191194166158765152285841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P07AtanP5 * (q11EdgeS002G024082P07AtanDown ^ 2)) = N3.frac (3889244429732646275691229057958649806117421909541643372956585400465760432926079872543079844855182243650572848191194166158765152285841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3889244429732646275691229057958649806117421909541643372956585400465760432926079872543079844855182243650572848191194166158765152285841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3889244429732646275691229057958649806117421909541643372956585400465760432926079872543079844855182243650572848191194166158765152285841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P07AtanP5 * (q11EdgeS002G024082P07AtanDown ^ 2)) = q11EdgeS002G024082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P07AtanDown ^ 2) 5 q11EdgeS002G024082P07AtanP5 q11EdgeS002G024082P07AtanP6 q11EdgeS002G024082P07AtanP5_exact hBridge19
def q11EdgeS002G024082P07AtanSeries : QI := ⟨((-15692964226649321044830833372082411865147431574813568648529658867359173079121157183799636016589312586453295911632230739021953672553423957783519861106738931931117 : Rat) / (45045 * 2 ^ 520)), ((-15692964226505683640415045074063885484301850786006159104186465611603433543364950634670358097956187714416642198106115504807971823944014316087089531289274340108307 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G024082P07AtanShifted : QI := ⟨((2115609753288747281540751646882352737649026143782798805848468446283284518103663837882862621563967887041514611943821723739367461903487204986249106596828370621544145746625940899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2115609753302445611916901120894642709521064080022235041449425836958895511290841510807695033456789417279143015849662640815758125141634835386593238998000229222479833489276285533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G024082P07AtanPositive : QI := ⟨((21045763225158051318056067506970755747408368733909691516438356489713721642893860141800910914243097934207533810148190453594471090318097260020510532980614714921005086242869726627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21045763225171749648505941920949386574547778735095927353945113200871337562802175244563688499565443747107520664708441547050292598899507862120159761042341277286984365748151792221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G024082P07AtanValue : QI := ⟨((784675490819 : Rat) / 549755813888), ((196168872705 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_fc32f4cfa10e2adb : q11EdgeS002G024082P07AtanSeries.lo = N3.frac (-15692964226649321044830833372082411865147431574813568648529658867359173079121157183799636016589312586453295911632230739021953672553423957783519861106738931931117) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5379b98d01a73005 : q11EdgeS002G024082P07AtanSeries.hi = N3.frac (-15692964226505683640415045074063885484301850786006159104186465611603433543364950634670358097956187714416642198106115504807971823944014316087089531289274340108307) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P07AtanSeries_exact : atser q11EdgeS002G024082P07AtanRatio = q11EdgeS002G024082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G024082P07AtanRatio q11EdgeS002G024082P07AtanDown q11EdgeS002G024082P07AtanUp q11EdgeS002G024082P07AtanH0 q11EdgeS002G024082P07AtanP6 q11EdgeS002G024082P07AtanSeries
    q11EdgeS002G024082P07AtanDown_exact q11EdgeS002G024082P07AtanUp_exact q11EdgeS002G024082P07AtanH0_exact q11EdgeS002G024082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P07AtanDown = N3.frac (-111983860853) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G024082P07AtanUp = N3.frac (-27995965213) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G024082P07AtanH0 = N3.frac (8916749021410116529106589585513578485675837706379334934634513295485832957689358353377291682855499070921642489116740492069373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7b488d4dc6a95de6
  have hBridge7 : q11EdgeS002G024082P07AtanP6 = N3.frac (3889244429732646275691229057958649806117421909541643372956585400465760432926079872543079844855182243650572848191194166158765152285841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ace2ad6386877f71
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-111983860853 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111983860852 rfl
  have hBridge11 : q11EdgeS002G024082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-111983860853 : Int) * (8916749021410116529106589585513578485675837706379334934634513295485832957689358353377291682855499070921642489116740492069373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-998531981674714407241987652549531517682017463375394113754793187293063990966686542243455834422884413663959990967461634136807416054955169 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanH0) = N3.frac (-998531981674714407241987652549531517682017463375394113754793187293063990966686542243455834422884413663959990967461634136807416054955169) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G024082P07AtanDown) = N3.frac (111983860853) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-111983860853) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (111983860853 : Int) * (3889244429732646275691229057958649806117421909541643372956585400465760432926079872543079844855182243650572848191194166158765152285841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (435532607042485996528475271218991712116008803297204944486119842695768997711627168081628228594331556308922092585582580243028518319882973426082373 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G024082P07AtanDown) * q11EdgeS002G024082P07AtanP6) = N3.frac (435532607042485996528475271218991712116008803297204944486119842695768997711627168081628228594331556308922092585582580243028518319882973426082373) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (435532607042485996528475271218991712116008803297204944486119842695768997711627168081628228594331556308922092585582580243028518319882973426082373 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (435532607042485996528475271218991712116008803297204944486119842695768997711627168081628228594331556308922092585582580243028518319882973426082373 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G024082P07AtanDown) * q11EdgeS002G024082P07AtanP6) / (13 : Rat)) = N3.frac (435532607042485996528475271218991712116008803297204944486119842695768997711627168081628228594331556308922092585582580243028518319882973426082373) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-998531981674714407241987652549531517682017463375394113754793187293063990966686542243455834422884413663959990967461634136807416054955169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (435532607042485996528475271218991712116008803297204944486119842695768997711627168081628228594331556308922092585582580243028518319882973426082373 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15692964226649321044830833372082411865147431574813568648529658867359173079121157183799636016589312586453295911632230739021953672553423957783519861106738931931117 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanH0) - (((-q11EdgeS002G024082P07AtanDown) * q11EdgeS002G024082P07AtanP6) / (13 : Rat))) = N3.frac (-15692964226649321044830833372082411865147431574813568648529658867359173079121157183799636016589312586453295911632230739021953672553423957783519861106738931931117) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-998531981674714407241987652549531517682017463375394113754793187293063990966686542243455834422884413663959990967461634136807416054955169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (435532607042485996528475271218991712116008803297204944486119842695768997711627168081628228594331556308922092585582580243028518319882973426082373 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15692964226646302803864028944126469531517883962248604707522809237093884268611275504645494440314506902829137193947009908920335585272339770151563072100896181086227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanH0) + (((-q11EdgeS002G024082P07AtanDown) * q11EdgeS002G024082P07AtanP6) / (13 : Rat))) = N3.frac (-15692964226646302803864028944126469531517883962248604707522809237093884268611275504645494440314506902829137193947009908920335585272339770151563072100896181086227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-27995965213 : Int) * 1099511627776 - (-111983860853 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G024082P07AtanUp - q11EdgeS002G024082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-15692964226646302803864028944126469531517883962248604707522809237093884268611275504645494440314506902829137193947009908920335585272339770151563072100896181086227 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15692964226505683640415045074063885484301850786006159104186465611603433543364950634670358097956187714416642198106115504807971823944014316087089531289274340108307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanH0) + (((-q11EdgeS002G024082P07AtanDown) * q11EdgeS002G024082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G024082P07AtanUp - q11EdgeS002G024082P07AtanDown)) = N3.frac (-15692964226505683640415045074063885484301850786006159104186465611603433543364950634670358097956187714416642198106115504807971823944014316087089531289274340108307) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G024082P07AtanSeries.lo = N3.frac (-15692964226649321044830833372082411865147431574813568648529658867359173079121157183799636016589312586453295911632230739021953672553423957783519861106738931931117) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc32f4cfa10e2adb
  have hBridge53 : q11EdgeS002G024082P07AtanSeries.hi = N3.frac (-15692964226505683640415045074063885484301850786006159104186465611603433543364950634670358097956187714416642198106115504807971823944014316087089531289274340108307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5379b98d01a73005
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-15692964226649321044830833372082411865147431574813568648529658867359173079121157183799636016589312586453295911632230739021953672553423957783519861106738931931117 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-15692964226649321044830833372082411865147431574813568648529658867359173079121157183799636016589312586453295911632230739021953672553423957783519861106738931931117 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanH0) - (((-q11EdgeS002G024082P07AtanDown) * q11EdgeS002G024082P07AtanP6) / (13 : Rat))) = q11EdgeS002G024082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-15692964226505683640415045074063885484301850786006159104186465611603433543364950634670358097956187714416642198106115504807971823944014316087089531289274340108307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-15692964226505683640415045074063885484301850786006159104186465611603433543364950634670358097956187714416642198106115504807971823944014316087089531289274340108307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G024082P07AtanDown * q11EdgeS002G024082P07AtanH0) + (((-q11EdgeS002G024082P07AtanDown) * q11EdgeS002G024082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G024082P07AtanUp - q11EdgeS002G024082P07AtanDown)) = q11EdgeS002G024082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_915e6af3bf5f0e2f : q11EdgeS002G024082P07AtanShifted.lo = N3.frac (2115609753288747281540751646882352737649026143782798805848468446283284518103663837882862621563967887041514611943821723739367461903487204986249106596828370621544145746625940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0e2620222b396a3 : q11EdgeS002G024082P07AtanShifted.hi = N3.frac (2115609753302445611916901120894642709521064080022235041449425836958895511290841510807695033456789417279143015849662640815758125141634835386593238998000229222479833489276285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P07AtanShifted_exact : atanS q11EdgeS002G024082P07AtanReduced = q11EdgeS002G024082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G024082P07AtanReduced q11EdgeS002G024082P07AtanRatio q11EdgeS002G024082P07AtanIndex q11EdgeS002G024082P07AtanSeries q11EdgeS002G024082P07AtanShifted
    q11EdgeS002G024082P07AtanIndex_exact q11EdgeS002G024082P07AtanRatio_exact q11EdgeS002G024082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G024082P07AtanSeries.lo = N3.frac (-15692964226649321044830833372082411865147431574813568648529658867359173079121157183799636016589312586453295911632230739021953672553423957783519861106738931931117) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc32f4cfa10e2adb
  have hBridge9 : q11EdgeS002G024082P07AtanSeries.hi = N3.frac (-15692964226505683640415045074063885484301850786006159104186465611603433543364950634670358097956187714416642198106115504807971823944014316087089531289274340108307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5379b98d01a73005
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-15692964226649321044830833372082411865147431574813568648529658867359173079121157183799636016589312586453295911632230739021953672553423957783519861106738931931117 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2115609753288747281540751646882352737649026143782798805848468446283284518103663837882862621563967887041514611943821723739367461903487204986249106596828370621544145746625940899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G024082P07AtanSeries.lo) = N3.frac (2115609753288747281540751646882352737649026143782798805848468446283284518103663837882862621563967887041514611943821723739367461903487204986249106596828370621544145746625940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-15692964226505683640415045074063885484301850786006159104186465611603433543364950634670358097956187714416642198106115504807971823944014316087089531289274340108307 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2115609753302445611916901120894642709521064080022235041449425836958895511290841510807695033456789417279143015849662640815758125141634835386593238998000229222479833489276285533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G024082P07AtanSeries.hi) = N3.frac (2115609753302445611916901120894642709521064080022235041449425836958895511290841510807695033456789417279143015849662640815758125141634835386593238998000229222479833489276285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G024082P07AtanShifted.lo = N3.frac (2115609753288747281540751646882352737649026143782798805848468446283284518103663837882862621563967887041514611943821723739367461903487204986249106596828370621544145746625940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_915e6af3bf5f0e2f
  have hBridge21 : q11EdgeS002G024082P07AtanShifted.hi = N3.frac (2115609753302445611916901120894642709521064080022235041449425836958895511290841510807695033456789417279143015849662640815758125141634835386593238998000229222479833489276285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0e2620222b396a3
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2115609753288747281540751646882352737649026143782798805848468446283284518103663837882862621563967887041514611943821723739367461903487204986249106596828370621544145746625940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2115609753288747281540751646882352737649026143782798805848468446283284518103663837882862621563967887041514611943821723739367461903487204986249106596828370621544145746625940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G024082P07AtanSeries.lo) = q11EdgeS002G024082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2115609753302445611916901120894642709521064080022235041449425836958895511290841510807695033456789417279143015849662640815758125141634835386593238998000229222479833489276285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2115609753302445611916901120894642709521064080022235041449425836958895511290841510807695033456789417279143015849662640815758125141634835386593238998000229222479833489276285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G024082P07AtanSeries.hi) = q11EdgeS002G024082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G024082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b5fda316ce069d83 : q11EdgeS002G024082P07AtanPositive.lo = N3.frac (21045763225158051318056067506970755747408368733909691516438356489713721642893860141800910914243097934207533810148190453594471090318097260020510532980614714921005086242869726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03188bfa2b6066bb : q11EdgeS002G024082P07AtanPositive.hi = N3.frac (21045763225171749648505941920949386574547778735095927353945113200871337562802175244563688499565443747107520664708441547050292598899507862120159761042341277286984365748151792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P07AtanPositive_exact : atanP q11EdgeS002G024082P07AtanMagnitude = q11EdgeS002G024082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G024082P07AtanMagnitude q11EdgeS002G024082P07AtanReduced q11EdgeS002G024082P07AtanShifted q11EdgeS002G024082P07AtanPositive
    q11EdgeS002G024082P07AtanReduced_exact q11EdgeS002G024082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P07AtanMagnitude = N3.frac (7957329829446302947) (1149616783125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1149616783125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1149616783124999999 rfl
  have hInt7 : (1 : Int) * 1149616783125000000 < (7957329829446302947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6807713046321302946 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G024082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G024082P07AtanShifted.lo = N3.frac (2115609753288747281540751646882352737649026143782798805848468446283284518103663837882862621563967887041514611943821723739367461903487204986249106596828370621544145746625940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_915e6af3bf5f0e2f
  have hBridge24 : q11EdgeS002G024082P07AtanShifted.hi = N3.frac (2115609753302445611916901120894642709521064080022235041449425836958895511290841510807695033456789417279143015849662640815758125141634835386593238998000229222479833489276285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0e2620222b396a3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2115609753302445611916901120894642709521064080022235041449425836958895511290841510807695033456789417279143015849662640815758125141634835386593238998000229222479833489276285533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21045763225158051318056067506970755747408368733909691516438356489713721642893860141800910914243097934207533810148190453594471090318097260020510532980614714921005086242869726627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082P07AtanShifted.hi) = N3.frac (21045763225158051318056067506970755747408368733909691516438356489713721642893860141800910914243097934207533810148190453594471090318097260020510532980614714921005086242869726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2115609753288747281540751646882352737649026143782798805848468446283284518103663837882862621563967887041514611943821723739367461903487204986249106596828370621544145746625940899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21045763225171749648505941920949386574547778735095927353945113200871337562802175244563688499565443747107520664708441547050292598899507862120159761042341277286984365748151792221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082P07AtanShifted.lo) = N3.frac (21045763225171749648505941920949386574547778735095927353945113200871337562802175244563688499565443747107520664708441547050292598899507862120159761042341277286984365748151792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G024082P07AtanPositive.lo = N3.frac (21045763225158051318056067506970755747408368733909691516438356489713721642893860141800910914243097934207533810148190453594471090318097260020510532980614714921005086242869726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5fda316ce069d83
  have hBridge46 : q11EdgeS002G024082P07AtanPositive.hi = N3.frac (21045763225171749648505941920949386574547778735095927353945113200871337562802175244563688499565443747107520664708441547050292598899507862120159761042341277286984365748151792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03188bfa2b6066bb
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21045763225158051318056067506970755747408368733909691516438356489713721642893860141800910914243097934207533810148190453594471090318097260020510532980614714921005086242869726627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21045763225158051318056067506970755747408368733909691516438356489713721642893860141800910914243097934207533810148190453594471090318097260020510532980614714921005086242869726627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082P07AtanShifted.hi) = q11EdgeS002G024082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21045763225171749648505941920949386574547778735095927353945113200871337562802175244563688499565443747107520664708441547050292598899507862120159761042341277286984365748151792221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21045763225171749648505941920949386574547778735095927353945113200871337562802175244563688499565443747107520664708441547050292598899507862120159761042341277286984365748151792221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082P07AtanShifted.lo) = q11EdgeS002G024082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G024082P07AtanValue_exact : atanI q11EdgeS002G024082P07AtanArgument = q11EdgeS002G024082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G024082P07AtanArgument q11EdgeS002G024082P07AtanMagnitude q11EdgeS002G024082P07AtanPositive q11EdgeS002G024082P07AtanValue
    q11EdgeS002G024082P07AtanMagnitude_exact q11EdgeS002G024082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P07AtanArgument = N3.frac (7957329829446302947) (1149616783125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1149616783125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1149616783124999999 rfl
  have hInt7 : (0 : Int) * 1149616783125000000 ≤ (7957329829446302947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7957329829446302947 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G024082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082P07AtanPositive.lo = N3.frac (21045763225158051318056067506970755747408368733909691516438356489713721642893860141800910914243097934207533810148190453594471090318097260020510532980614714921005086242869726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5fda316ce069d83
  have hBridge10 : q11EdgeS002G024082P07AtanPositive.hi = N3.frac (21045763225171749648505941920949386574547778735095927353945113200871337562802175244563688499565443747107520664708441547050292598899507862120159761042341277286984365748151792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03188bfa2b6066bb
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1569350981638 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21045763225158051318056067506970755747408368733909691516438356489713721642893860141800910914243097934207533810148190453594471090318097260020510532980614714921005086242869726627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5880621037002469254948779195127159332310914987298765950585647331571546201602010094314193622204873961411092156227731240020954142346014754584623285232551132872957197164899991552 rfl
  have hInt13 : (21045763225158051318056067506970755747408368733909691516438356489713721642893860141800910914243097934207533810148190453594471090318097260020510532980614714921005086242869726627 : Int) * 1099511627776 < ((1569350981638 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8864366956265701798525633794232761048848949109102219393641838636017488484302846438157496508677161314475076912424863099840064989764925998424095067293793059127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G024082P07AtanPositive.lo) = N3.frac (1569350981638) 1099511627776 := root129_rdn_cert (1569350981638 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1569350981640 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21045763225171749648505941920949386574547778735095927353945113200871337562802175244563688499565443747107520664708441547050292598899507862120159761042341277286984365748151792221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6197106654489261489892835433593207035683307514178485489680702761785694831923451182661673899765324232068771520469344943818658739044640106346734924740866394013317128443444330495 rfl
  have hInt17 : (21045763225171749648505941920949386574547778735095927353945113200871337562802175244563688499565443747107520664708441547050292598899507862120159761042341277286984365748151792221 : Int) * 1099511627776 ≤ (1569350981640 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8547881338778909563581577555766713345476556582222499854546783205803339853981405349810016231116711043817397548183249396042360393066300646661983427785477797986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G024082P07AtanPositive.hi) = N3.frac (1569350981640) 1099511627776 := root129_rup_cert (1569350981640 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G024082P07AtanValue.lo = N3.frac (784675490819) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G024082P07AtanValue.hi = N3.frac (196168872705) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1569350981638 : Int) * 549755813888 = (784675490819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G024082P07AtanPositive.lo) = q11EdgeS002G024082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1569350981640 : Int) * 137438953472 = (196168872705 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G024082P07AtanPositive.hi) = q11EdgeS002G024082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G024082P07 : EV := ⟨⟨((-381370767409 : Rat) / 549755813888), ((-762741534815 : Rat) / 1099511627776)⟩, ⟨((269830923799 : Rat) / 1099511627776), ((539661847601 : Rat) / 2199023255552)⟩, ⟨((784675490819 : Rat) / 549755813888), ((196168872705 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G024082P07AtU_exact : edge q11EdgeS002G024082P07U q11EdgeS002G024082Y = q11EdgeS002G024082P07 := by
  refine q11Edge082_exact q11EdgeS002G024082P07U q11EdgeS002G024082Y q11EdgeS002G024082P07LogArgument q11EdgeS002G024082P07AtanArgument q11EdgeS002G024082P07LogValue q11EdgeS002G024082P07AtanValue q11EdgeS002G024082P07
    q11EdgeS002G024082P07LogArgument_exact q11EdgeS002G024082P07AtanArgument_exact q11EdgeS002G024082P07LogValue_exact q11EdgeS002G024082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P07U = N3.frac (7957329829446302947) (6290323220321280625) := rfl
  have hBridge5 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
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
  have hInt17 : 0 < (6290323220321280625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6290323220321280624 rfl
  have hInt18 : (0 : Int) * 6290323220321280625 ≤ (7957329829446302947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7957329829446302947 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G024082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10064517152514049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10064517152514048 rfl
  have hInt22 : (0 : Int) * 10064517152514049 ≤ (1839386853000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839386853000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G024082P07LogValue.lo = N3.frac (269830923799) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G024082P07LogValue.hi = N3.frac (539661847601) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (269830923799 : Int) * (1099511627776 : Int) = (269830923799 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P07LogValue.lo) = N3.frac (269830923799) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (539661847601 : Int) * (2199023255552 : Int) = (539661847601 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P07LogValue.hi) = N3.frac (539661847601) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G024082P07AtanValue.lo = N3.frac (784675490819) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G024082P07AtanValue.hi = N3.frac (196168872705) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((269830923799 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-829680703977 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P07LogValue.lo) - (1 : Rat)) = N3.frac (-829680703977) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6290323220321280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6916283523212621541686640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7957329829446302947 : Int) * (-829680703977 : Int) * (6916283523212621541686640640000 : Int) = (-6602043014672189973186969720219 : Int) * 6290323220321280625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P07LogValue.lo) - (1 : Rat))) = N3.frac (-6602043014672189973186969720219) (6916283523212621541686640640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86453544040157769271083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1839386853000000 : Int) * (784675490819 : Int) * (86453544040157769271083008 : Int) = (22551902838809231290734375 : Int) * 10064517152514049 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G024082Y * q11EdgeS002G024082P07AtanValue.lo) = N3.frac (22551902838809231290734375) (86453544040157769271083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6916283523212621541686640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86453544040157769271083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6916283523212621541686640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6602043014672189973186969720219 : Int) * 86453544040157769271083008 + (22551902838809231290734375 : Int) * 6916283523212621541686640640000) * (6916283523212621541686640640000 : Int) = (-4797890787567451469928219720219 : Int) * 6916283523212621541686640640000 * 86453544040157769271083008 := rfl
  have hBridge57 : ((q11EdgeS002G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P07AtanValue.lo)) = N3.frac (-4797890787567451469928219720219) (6916283523212621541686640640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((539661847601 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1659361407951 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1659361407951) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6290323220321280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13832567046425243083373281280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7957329829446302947 : Int) * (-1659361407951 : Int) * (13832567046425243083373281280000 : Int) = (-13204086029320507956885600531597 : Int) * 6290323220321280625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P07LogValue.hi) - (1 : Rat))) = N3.frac (-13204086029320507956885600531597) (13832567046425243083373281280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (21613386010039442317770752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1839386853000000 : Int) * (196168872705 : Int) * (21613386010039442317770752 : Int) = (5637975709709492927578125 : Int) * 10064517152514049 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G024082Y * q11EdgeS002G024082P07AtanValue.hi) = N3.frac (5637975709709492927578125) (21613386010039442317770752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13832567046425243083373281280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (21613386010039442317770752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13832567046425243083373281280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13204086029320507956885600531597 : Int) * 21613386010039442317770752 + (5637975709709492927578125 : Int) * 13832567046425243083373281280000) * (13832567046425243083373281280000 : Int) = (-9595781575106432483235600531597 : Int) * 13832567046425243083373281280000 * 21613386010039442317770752 := rfl
  have hBridge77 : ((q11EdgeS002G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P07AtanValue.hi)) = N3.frac (-9595781575106432483235600531597) (13832567046425243083373281280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6916283523212621541686640640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-762741534818 : Int) * 6916283523212621541686640640000 ≤ (-4797890787567451469928219720219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1876295758776871704237814317056 rfl
  have hInt80 : (-4797890787567451469928219720219 : Int) * 1099511627776 < ((-762741534818 : Int)+1) * 6916283523212621541686640640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5039987764435749837448826322943 rfl
  have hBridge81 : (rdn ((q11EdgeS002G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P07AtanValue.lo))) = N3.frac (-762741534818) 1099511627776 := root129_rdn_cert (-762741534818 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13832567046425243083373281280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-762741534815 : Int)-1) * 13832567046425243083373281280000 < (-9595781575106432483235600531597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7391055527407842344172653641727 rfl
  have hInt84 : (-9595781575106432483235600531597 : Int) * 1099511627776 ≤ (-762741534815 : Int) * 13832567046425243083373281280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6441511519017400739200627638272 rfl
  have hBridge85 : (rup ((q11EdgeS002G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P07AtanValue.hi))) = N3.frac (-762741534815) 1099511627776 := root129_rup_cert (-762741534815 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G024082P07.g.lo = N3.frac (-381370767409) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-762741534818 : Int) * 549755813888 = (-381370767409 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P07AtanValue.lo))) = q11EdgeS002G024082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G024082P07.g.hi = N3.frac (-762741534815) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-762741534815 : Int) * 1099511627776 = (-762741534815 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P07AtanValue.hi))) = q11EdgeS002G024082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G024082P07.l.lo = N3.frac (269830923799) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (269830923799 : Int) * 1099511627776 = (269830923799 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P07LogValue.lo) = q11EdgeS002G024082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G024082P07.l.hi = N3.frac (539661847601) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (539661847601 : Int) * 2199023255552 = (539661847601 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P07LogValue.hi) = q11EdgeS002G024082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G024082P07.a.lo = N3.frac (784675490819) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (784675490819 : Int) * 549755813888 = (784675490819 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G024082P07AtanValue.lo = q11EdgeS002G024082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G024082P07.a.hi = N3.frac (196168872705) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (196168872705 : Int) * 137438953472 = (196168872705 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G024082P07AtanValue.hi = q11EdgeS002G024082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G024082P07_exact : edge (q11EdgeS002G024082X - pinnedEdge 7) q11EdgeS002G024082Y = q11EdgeS002G024082P07 := by
  rw [q11EdgeS002G024082P07U_exact]
  exact q11EdgeS002G024082P07AtU_exact

end Li2Lean.P0.Q11Data
end
